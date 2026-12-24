import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {loadFusion} from "../host/fusion.mjs";
import {trial} from "../host/trial.mjs";
import {material, part, box, cylinder, tube, dot, mark, legend} from "./geometry.mjs";

const shell=material("Computer case","a8b4ba",.68,.39);
const dark=material("Key caps","273039",.07,.46);
const frame=material("Display surround","151c22",.15,.48);
const trim=material("Recessed trim","667881",.56,.33);
const paper=material("Display","152f43",.01,.73);
const data=material("Moving antenna trace","61ecd3",.01,.72);
const axis=material("Display text","f0f7f9",.01,.72);
const grid=material("Plot rules","476477",.01,.79);
const key=material("Key legends","d6dde0",.02,.64);
const angle=.10, pitch=65*Math.PI/180;

function place([x,y,z],point) {
  const c=Math.cos(angle),s=Math.sin(angle);
  return [x*c-y*s+(point?391:0),x*s+y*c-(point?32:0),z];
}

function lid([x,y,z],point) {
  const c=Math.cos(pitch),s=Math.sin(pitch);
  return place([x,y*c-z*s+(point?91:0),y*s+z*c+(point?13:0)],point);
}

function keyboard() {
  for (const x of [-130,130]) for (const y of [-84,84]) cylinder(dark,x,y,0,6,2);
  box(shell,0,0,2,302,200,10,9,1.6);
  box(trim,0,28,12,277,111,.31,4);
  box(dark,0,28,12.31,275,109,.23,3.6);
  box(trim,0,-63,12,111,63,.23,3.6);
  box(shell,0,-63,12.23,109.7,61.7,.21,3.1);
  for(const s of [-1,1]) {
    tube(trim,[[s*99,91,13],[s*136,91,13]],3.8,24);
    for(let j=0;j<2;j++) box(frame,s*150.95,37+24*j,5.86,.31,12,3.3);
    for(let j=0;j<4;j++) for(let i=0;i<50;i++)
      dot(trim,s*(141+j*1.6),-19+i*2,12.04,.48,6);
  }
  const keys=[
    [14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14],
    [18,18,18,18,18,18,18,18,18,18,18,18,18,34],
    [25,18,18,18,18,18,18,18,18,18,18,18,18,27],
    [30,18,18,18,18,18,18,18,18,18,18,18,40],
    [39,18,18,18,18,18,18,18,18,18,18,49],
    [19,19,19,24,94,23,18,18,18,18]
  ];
  const labels=[""," 1234567890-"," QWERTYUIOP"," ASDFGHJKL"," ZXCVBNM"];
  for(const [row,widths] of keys.entries()) {
    const scale=270/widths.reduce((a,b)=>a+b);
    let left=-135;
    for(const [j,w] of widths.entries()) {
      const x=left+w*scale/2, y=73.5-row*18.2;
      left+=w*scale;
      box(dark,x,y,12.54,w*scale-1.64,row?16.5:12,1.94,2,.51);
      const glyph=labels[row]?.[j];
      if(glyph&&glyph!==" ")legend(key,x,y,14.51,3.05,glyph);
      else if(w<70)mark(trim,x,y,14.51,5.2,1.25);
    }
  }
}

async function traces() {
  const fusion=await loadFusion(readFileSync(new URL("../dist/fusion.wasm",import.meta.url)));
  return [0,.25].map(speed=>{
    const input=execFileSync("python3",["-B","checks/roll.py","--flex-speed",String(speed)],
      {cwd:new URL("../",import.meta.url)});
    const recording=JSON.parse(input);
    const {trace,epochs,stop}=trial(recording,fusion);
    if(stop||!epochs.length||epochs.some(e=>e.reason!=="accepted"))
      throw new Error("Replay display requires complete trials with all fixes accepted");
    const fixes=new Map(epochs.map(e=>[e.measuredUs,e.prediction.state[5]]));
    const points=[];
    for(const row of trace) {
      const t=row.measuredUs/1e6;
      if(fixes.has(row.measuredUs)) points.push([t,fixes.get(row.measuredUs)]);
      points.push([t,row.state[5]]);
    }
    return {points,time:epochs[0].measuredUs/1e6,first:trace[epochs[0].measuredUs/recording.stepUs].state[5]};
  });
}

function display(rigid,moving) {
  box(shell,0,94,-4,302,189,5.8,7,.84);
  box(frame,0,94,1.8,300,187,.92,6,.27);
  box(paper,0,94,2.72,284,170,.2,1);
  dot(trim,0,182,2.75,1.53,16);
  dot(dark,0,182,2.79,.94,16);
  const text=(m,x,y,size,s)=>legend(m,x,y,3.11,size,s);
  text(axis,-75.8,164,7.5,"SIMULATED ROLL");
  text(data,91,164,5.15,"OFFLINE REPLAY");
  mark(grid,0,152,3,264,.67);
  text(axis,-71,141,5.22,"FUSELAGE DOWN   m/s");
  mark(axis,20,141,3.03,13,1.26);
  text(axis,46,141,4.78,"RIGID");
  mark(data,76,141,3.05,13,1.73);
  text(data,104,141,4.78,"MOVING");
  const X=t=>-94+55*t, Y=v=>57+345*v;
  for(const v of [-.05,0,.1,.2]) {
    mark(grid,16,Y(v),3,220,.55);
    text(axis,-116,Y(v),4.64,String(v));
  }
  for(const t of [0,1,2,3,4]) {
    mark(grid,X(t),83,3,.54,88);
    text(axis,X(t),31.5,4.6,String(t));
  }
  text(axis,-116,31.5,4.15,"TIME  s");
  function plot(points,m,z,width) {
    for(let i=1;i<points.length;i++) {
      const [a,b]=points[i-1],[c,d]=points[i];
      if(d<-.05||d>.2||c>4)throw new Error("Velocity outside plot");
      const dx=X(c)-X(a),dy=Y(d)-Y(b);
      const l=Math.hypot(dx,dy);
      if(l>0) mark(m,(X(a)+X(c))/2,(Y(b)+Y(d))/2,z,l+.14,width,Math.atan2(dy,dx));
    }
  }
  plot(rigid.points,axis,3.08,1.16);
  plot(moving.points.filter(([t])=>t>=moving.time),data,3.15,1.63);
  dot(data,X(moving.time),Y(moving.first),3.18,2.62,24);
  text(data,0,18.9,5.45,"FIRST FIX   MOVING   "+moving.first.toFixed(3)+" m/s");
}

export async function computer() {
  const [rigid,moving]=await traces();
  part("Computer base","Replay",
    "A computer replays a saved file in measurement order.  Each epoch closes after 250 ms.  The computer dimensions are illustrative.",
    keyboard,place);
  part("Down velocity","Replay",
    "The fuselage stays at constant altitude.  At the first fix the filter estimates "+
    rigid.first.toFixed(5)+" m/s down with the rigid antenna and "+moving.first.toFixed(5)+
    " m/s with local antenna motion.  The time axis gives the measurement time, 250 ms before the result becomes available.",
    ()=>display(rigid,moving),lid);
}
