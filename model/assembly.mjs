import {readFileSync, writeFileSync} from "node:fs";
import {computer} from "./computer.mjs";
import {gzipSync} from "node:zlib";
import {material, part, box, cylinder, tube, curve, dot, mark, legend, turned, save} from "./geometry.mjs";

const plate=material("Hard anodized plate","334451",.6,.44);
const edge=material("Milled edge","9daeb8",.76,.36);
const inox=material("Fastener","c1c9ce",.8,.28);
const tin=material("Solder and lead frame","c1c4bc",.68,.3);
const brass=material("Plated contacts","e5b357",.68,.3);
const resin=material("Black resin","242c33",.05,.5);
const chip=material("Mold compound","3b4147",.07,.59);
const rubber=material("Cable jacket","20282e",0,.64);
const recess=material("Socket interior","0e151c",0,.84);
const white=material("Silkscreen","f4f5ea");
const ink=material("Marking ink","415462");
const etch=material("Laser mark","adb8b8");
const ceramic=material("Ceramic","c09b72");
const body=material("Antenna radome","e1e7e7",.03,.35);
const nucleo=material("White solder mask","e4e6de",.02,.39);
const trace=material("Covered track","ccd6cf");
const receiver=material("Receiver solder mask","a52932",.02,.38);
const sensor=material("Inertial board","116a62",.02,.37);
const field=material("Magnetic board","18488a",.02,.39);
const link=material("Bus adapter","30536b",.12,.38);
const fanout=material("Interconnect","1c4148",.02,.43);
const blue=material("User switch","0077b5");
const red=material("Positive supply","a92e2b");
const led=material("Indicator","b4c955");
const channelA=material("A identification","00847b");
const channelB=material("B identification","d76524");
const all=[-1,1];

function screw(x,y,z,r=2.35) {
  cylinder(edge,x,y,z,r+.32,.28);
  cylinder(inox,x,y,z+.28,r,.87);
  cylinder(chip,x,y,z+1.15,r*.55,.035,6);
  dot(recess,x,y,z+1.19,r*.45,6);
}

function base(x,y,w,d) {
  box(plate,x,y,1.7,w,d,3.3,5,.55);
  box(edge,x,y,5,w-.7,d-.7,1,4.65,.23);
  box(plate,x,y,6,w-1.9,d-1.9,.4,4.05,.18);
  for(const i of all) for(const j of all) {
    const a=x+i*(w/2-6), b=y+j*(d/2-6);
    cylinder(rubber,a,b,0,4.3,1.7);
    screw(a,b,6.4);
  }
}

function pcb(m,x,y,w,d,z=13,h=1.6) {
  box(m,x,y,z-h,w,d,h,1.2,.17);
  for (const i of all) for (const j of all) {
    const u=x+i*(w/2-3.1), v=y+j*(d/2-3.1);
    cylinder(brass,u,v,6.4,1.9,z-h-6.4,6);
    screw(u,v,z,1.5);
  }
}

function passive(x,y,z,m=ceramic,scale=1) {
  box(m,x,y,z,1.4*scale,.92*scale,.72*scale);
  for(const i of all) box(tin,x+i*.78*scale,y,z,.43*scale,scale,.75*scale);
}

function row(x,y,z,count,step=1.6,scale=1) {
  for (let i=0;i<count;i++) passive(x,y+step*i,z,i%3?ceramic:resin,scale);
}

function qfp(x,y,z,size,count,pitch) {
  box(chip,x,y,z+.18,size,size,1.43,.62,.18);
  dot(ink,x-size/2+1,y+size/2-1,z+1.63,.38);
  for (let i=0;i<count;i++) for (const side of all) {
    const u=pitch*(i-(count-1)/2), v=side*(size/2+.48);
    box(tin,x+u,y+v,z,pitch*.49,1.2,.4);
    box(tin,x+v,y+u,z,1.2,pitch*.49,.4);
    box(tin,x+u,y+v-side*.39,z+.4,pitch*.49,.34,.46);
    box(tin,x+v-side*.39,y+u,z+.4,.34,pitch*.49,.46);
  }
}

function header(x,y,z,count,sockets=false,rows=2) {
  const h=sockets?8.6:2.55;
  box(resin,x,y-1.27*(count-1),z,2.54*rows,2.54*count,h,.35,.14);
  for(let i=0;i<count;i++) for(let j=0;j<rows;j++) {
    const u=x+(j-.5*(rows-1))*2.54,v=y-2.54*i;
    if (sockets) {
      mark(ink,u,v,z+h+.01,1.54,1.54);
      mark(recess,u,v,z+h+.02,1.23,1.23);
    } else {
      box(brass,u,v,z+h,.64,.64,4.6);
      box(brass,u,v,z+h+4.6,.61,.61,.34,0,.14);
    }
  }
}

function microUSB(x,y,z,sign) {
  box(tin,x,y,z,7.7,5.6,2.75,.35,.13);
  box(recess,x,y+sign*2.78,z+.27,6.75,.2,2.14);
  box(resin,x,y+sign*2.88,z+.76,5.4,.2,.6);
  for(const i of all) mark(ink,x+i*2,y,z+2.77,1,1.4);
  for(let i=-2;i<=2;i++) box(tin,x+.65*i,y-sign*3.1,z,.38,.68,.44);
}

function ethernet() {
  box(inox,9,-62.6,13,16.1,17,13.55,.65,.29);
  box(resin,9,-71.1,14.6,14.95,.32,11.55);
  box(recess,9,-71.28,15.4,12.3,.22,7.2);
  box(recess,9,-71.3,22.49,6.5,.2,2.94);
  for (let i=0;i<8;i++) box(brass,4.55+1.27*i,-71.42,15.4,.5,.16,2.8);
  for (const i of all) {
    box(i<0?led:channelB,9+5.67*i,-71.45,23.7,2.64,.15,1.68);
    for(let j=0;j<2;j++) mark(ink,9+i*4.7,-67+6*j,26.57,1.5,3.3);
  }
}

part("Recorder base","Common","Bench layout.  Supports, fasteners, clearances, and materials are illustrative.",()=>{
  base(0,8,181,180);
  legend(etch,0,-76,6.42,2.6,"INERTIAL RECORDER");
  for(const s of all) {
    const m=s<0?channelA:channelB;
    mark(m,61*s,-72,6.42,27,1.1);
    legend(white,61*s,-67.2,6.42,4,"CH "+(s<0?"A":"B"));
    for(const [y,name] of [[64,"GNSS"],[20,"IMU"],[-24,"BUS"]])
      legend(etch,61*s,y,6.42,2.35,name);
  }
});

part("Header interface","Common","This carrier groups connections from both recorder headers.  Its traces and pin assignments remain open.  The harnesses show where each signal group goes.",()=>{
  box(fanout,0,0,7.8,86,140,1.6,3,.14);
  for(const s of all) {
    for (const y of [-66,66]) {
      cylinder(edge,39*s,y,6.4,2.4,1.4,6);
      screw(39*s,y,9.4,1.7);
    }
    for(const y of [-43,0,43]) {
      box(resin,39.8*s,y,9.4,6.4,12,5,.55,.19);
      mark(s<0?channelA:channelB,39.8*s,y,14.42,3.2,9);
    }
    box(resin,30.48*s,-7.7,9.4,5.3,89,2);
  }
  box(resin,0,68.4,9.4,10,3.2,5,.35,.14);
});

part("NUCLEO-F767ZI","Common","Both channels use one STM32F767ZI timer.  The proposed recorder stores the device bytes, source, status, and capture times.  A computer replays the recording.",()=>{
  box(nucleo,0,0,11.4,70,133.34,1.6,1.6,.17);
  for(const x of [-27,0,27]) {
    const w=x===0?30:14;
    mark(recess,x,41.35,13.02,w,1.05);
    mark(edge,x,40.62,13.02,w,.22);
  }
  for(const [x,y] of [[-24.13,38.5],[24.13,37.3],[-22.86,-37.4],[22.86,-37.4],[8.9,-13.3]]) {
    cylinder(edge,x,y,9.4,2.6,2,6);
    screw(x,y,13,1.82);
  }
  for(const s of all) {
    header(30.48*s,35.5,13,35);
    header(23.1*s,25.2,13,8,true);
    header(23.1*s,1.8,13,15,true);
    if (s===1) header(23.1,34.5,13,3,true);
    for (let k=0;k<8;k++) {
      const u=11.25+k*.5;
      mark(trace,s*(u+4.6),5.3-k,13.02,9.1,.23);
      mark(trace,s*(u+1.5),8.2+k,13.02,6.9,.23,s*Math.PI/4);
    }
    for(const y of [-3.4,4.8,12.9]) row(s*13.7,y,13,3,1.54,.85);
    row(s*17.75,-27,13,13,1.46,.93);
    row(s*16,20,13,4);
    const x=28.25*s;
    box(resin,x,-62,13,6.2,6.2,2.6,.46,.21);
    box(inox,x,-62,15.6,5.85,5.85,.54,.5);
    cylinder(s<0?blue:resin,x,-62,16.14,2.14,2.6);
    legend(ink,x,-56.8,13.02,1.16,s<0?"USER":"RESET");
    header(31.65*s,63.5,13,3,false,1);
    legend(ink,s*30,39.25,13.02,1.14,s<0?"CN11":"CN12");
  }
  qfp(0,4.3,13,20,36,.5);
  legend(etch,0,5.7,14.64,1.55,"STM32");
  legend(etch,0,2.8,14.64,1.35,"F767ZI");
  qfp(0,51,13,7,12,.5);
  legend(etch,0,51,14.64,.86,"DEBUG");
  qfp(0,-26.5,13,5,8,.5);
  box(chip,6,-45,13,12.8,6.7,1.7,.39,.14);
  for (const s of all) for (let j=0;j<8;j++)
    box(tin,1.56+j*1.27,-45+s*3.9,13,.64,1.4,.78);
  legend(etch,6,-45,14.73,1.15,"PHY");
  for(const [x,y] of [[-5.5,45.3],[5.5,45.3],[15,44.4],[23,47],[13,-34],[-6,-30.8],[-13,-59],[-19,-60],[-9,27]]) row(x,y,13,5);
  for(let i=0;i<5;i++) {
    passive(-6+2.9*i,-10,13);
    passive(-6+2.9*i,-19,13,resin);
    passive(-6+2.9*i,-22,13);
    passive(-6+2.9*i,18.5,13);
  }
  box(chip,-11.6,32,13,5,6.9,2.15,.35,.09);
  for(let i=-1;i<=1;i++) box(tin,-7.95,32+2*i,13,2.4,.8,1);
  box(tin,-15.6,32,13,3,5,1.2);
  for(let i=0;i<3;i++) {
    passive(-4+4*i,38,13,[led,red,blue][i],1.45);
    passive(-4+4*i,35.3,13,resin,1.19);
  }
  header(-26.5,58.5,13,6,false,1);
  header(-16.8,62.4,13,4);
  header(0,62.8,13,2);
  header(14.2,33,13,2);
  header(-2,30,13,1);
  box(chip,24.7,44.4,13,4,3.8,1.39);
  box(tin,-11.3,-31.3,13,6,3,1.16,.88,.23);
  legend(blue,-11.6,-42.2,13.03,1.95,"NUCLEO");
  legend(ink,-11.6,-46.5,13.03,1.65,"F767ZI");
  legend(ink,12.6,59.1,13.02,1.38,"ST-LINK");
  legend(ink,-20.4,46.4,13.02,1.24,"SWD");
  microUSB(14,65,13,1);
  microUSB(-14.8,-65,13,-1);
  ethernet();
});

part("Power input","Common","Regulated supply for the recorder and instruments.  The terminal, regulator, and distribution are representative.  Current demand and interference require bench measurements.",()=>{
  pcb(fanout,0,84,55,21);
  box(resin,0,84,13,11,5.5,3.4,.55,.17);
  box(sensor,0,90.8,13,11.8,7,9,.55,.3);
  for(const i of all) {
    const x=i*2.7;
    cylinder(inox,x,90.8,22,1.95,.3);
    mark(recess,x,90.8,22.31,3.2,.55,.6);
    box(recess,x,94.31,14.56,3.91,.1,3.57);
    cylinder(inox,i*16,84,13,4.2,9);
    cylinder(chip,i*16,84,13.4,4.27,8);
    for(let j=-1;j<=1;j++) mark(ink,i*16,84,22.02,6,.22,j*Math.PI/3);
    row(i*9,81,13,5,1.55,1.15);
    for(let j=0;j<2;j++) {
      const u=x+i*(j-.5)*1.6;
      curve(i<0?rubber:red,[u,68.7,14],[u,68.7,22],[u,83,22],[u,83,16],.69);
    }
  }
  legend(white,18,77,13.02,1.5,"POWER");
  legend(white,-18,77,13.02,1.5,"DC IN");
});

function harness(s,m,y,to,count) {
  const width=1.25*count+1.1;
  box(resin,s*to,y,13,4.1,width,3.2,.32,.1);
  for (let i=0;i<count;i++) {
    const v=y+(i-(count-1)/2)*1.25;
    const jacket=i===0?rubber:i===count-1?red:i%2?m:etch;
    curve(jacket,[s*40,v,14.18],[s*40,v,22],[s*to,v,23],[s*to,v,16.1],.52,10);
  }
}

function gnss(s,m) {
  const x=s*62, y=43;
  pcb(receiver,x,y,30.48,30.48);
  box(resin,x,y,13,10.1,9.7,2.5,.6,.14);
  box(inox,x,y,13.64,9.84,9.48,1.88,.51,.25);
  box(white,x,y,15.52,8.46,7.94,.06,.32);
  mark(ink,x,y+2.4,15.59,6.2,.96);
  legend(ink,x,y,15.6,1.24,"M10S");
  for(let i=0;i<13;i++) mark(ink,x-3.15+i*.5,y-2.43,15.6,i%3?.21:.37,1.22);
  for (let i=0;i<9;i++) for(const side of all)
    box(tin,x+side*5.22,y+(i-4)*1.03,13,.87,.54,.56);
  row(x-s*7.8,y-5.4,13,8);
  box(chip,x+s*6.1,y+8.6,13,4.5,3.2,.9,.35,.14);
  passive(x,y+8.6,13,ceramic,1.7);
  passive(x,y-8.3,13,led,1.3);
  box(body,x+s*6.1,y-8.6,13,4.85,3.56,2.96,.34,.15);
  mark(recess,x+s*6.1,y-8.6,15.98,3.62,1.8);
  for (let i=-3;i<=3;i++) {
    const u=x+2.54*i;
    dot(brass,u,y+12.7,13.02,.98);
    dot(recess,u,y+12.7,13.03,.58);
  }
  legend(white,x,y-12.2,13.02,1.51,"MAX-M10S");
  box(brass,x+s*11.55,y,13,7.3,6.5,6,.3,.14);
  for(const [start,l,r,n] of [[76.6,5.4,3.1,24],[81.9,6.8,4.18,6],[88.7,2.6,3.43,24]])
    tube(brass,[[s*start,y,16],[s*(start+l),y,16]],r,n);
  for(let i=0;i<6;i++) tube(brass,[[s*(77.8+i*.6),y,16],[s*(78.1+i*.6),y,16]],3.34,20);
  harness(s,m,y,49.6,5);
}

function imu(s,m) {
  const x=s*62;
  pcb(sensor,x,0,25,22);
  box(chip,x,0,13,2.5,3,.91,.23,.085);
  dot(etch,x-.72,.98,13.925,.16);
  for (const i of all) {
    row(x+3.74*i,-2.27,13,4,1.5,.83);
    mark(white,x,3.46*i,13.02,3.7,.17);
    mark(white,x+2.4*i,0,13.02,5,.17,Math.PI/2);
  }
  for(let i=-2;i<=2;i++) {
    dot(brass,x+9.97*s,i*2.54,13.02,1.04);
    dot(recess,x+9.97*s,i*2.54,13.03,.48);
  }
  legend(white,x,7.3,13.02,1.24,"ICM-42688-P");
  legend(white,x,-7.3,13.02,1.45,s<0?"SPI4":"SPI5");
  harness(s,m,0,52,7);
}

function adapter(x,y,dir,m) {
  pcb(link,x,y,27,22);
  const u=x-2*dir;
  box(chip,u,y,13,3,3,1.04,.24,.1);
  dot(etch,u-.96,y+1,14.06,.17);
  for(const i of all) {
    for(let j=-2;j<=2;j++) box(tin,u+.5*j,y+i*1.93,13,.23,1.04,.4);
    row(u+i*3.9,y-2.6,13,5,1.32,.8);
    passive(u+i*4.6,y+4.42,13);
  }
  legend(white,x-dir*1.5,y+7.9,13.02,1.39,"PCA9615");
  legend(white,x-dir*1.5,y-7.9,13.02,1.31,"SCL SDA");
  const jack=x+dir*10;
  box(resin,jack,y,13,8.2,11.8,8.4,.64,.26);
  box(ink,jack+dir*4.68,y,13.61,2.8,10.8,7.3,.5,.2);
  box(m,jack+dir*5.67,y,15.1,4,8.7,5,.7,.24);
  box(inox,jack+dir*.4,y,21.4,6.5,3.2,.43);
}

function strain(s,x,y,z,dir,m,r) {
  const axial=(a,b,radius,mat) => tube(mat,[[s*(x+dir*a),y,z],[s*(x+dir*b),y,z]],radius,20);
  axial(0,6,r*1.43,rubber);
  for(let i=0;i<5;i++) axial(i*1.16,i*1.16+.68,r*(1.63-i*.08),resin);
  axial(6,8.2,r*1.18,m);
}

function antenna(s,m) {
  const x=166*s, y=49;
  for(const i of all) for(const j of all) cylinder(rubber,x+i*30,y+j*30,0,3.6,3.5);
  box(edge,x,y,3.5,77,77,2.9,7,.5);
  for(const i of all) for(const j of all) screw(x+i*30,y+j*30,6.4,2.1);
  turned(rubber,x,y,[[27,6.4],[28,7.1],[28,9.5],[27.5,10.1]]);
  turned(plate,x,y,[[27.5,10.1],[27.9,10.4],[27.9,16.1],[27.2,16.9]]);
  turned(m,x,y,[[27.2,16.9],[27.45,17.1],[27.45,18.5],[27.2,18.7]]);
  turned(body,x,y,[[27.2,18.7],[27.4,19.2],[27.4,20.1],[27.21,21.1],
    [26.6,22.25],[25.5,23.5],[24.1,24.6],[22.6,25.37],[20.8,25.84],[18.6,26]],true);
  legend(ink,x,y+1.8,26.02,2.6,"GNSS");
  legend(m,x,y-4.1,26.02,3.5,s<0?"A":"B");
  mark(m,x,y+6.8,26.02,12.1,.82);
  tube(resin,[[s*134,y,13.3],[s*140,y,13.3]],3.65,24);
}

function compass(s,m) {
  const x=s*187, y=-43;
  pcb(field,x,y,25.4,17.78);
  box(resin,x,y,13,2,2,.7,.18,.07);
  dot(etch,x-.6,y+.6,13.72,.16);
  row(x+3.82*s,y-2.14,13,4,1.48,.81);
  passive(x-3.37*s,y,13);
  for(const i of all) {
    box(white,x+i*9.56,y,13,4.7,5.31,2.99,.22,.11);
    mark(recess,x+i*9.56,y,16,2.7,4);
  }
  legend(white,x,y+5.63,13.02,1.42,"LIS2MDL");
  for (let i=-2;i<=2;i++){
    dot(brass,x+i*2.54,y-6.5,13.02,.87);
    dot(recess,x+i*2.54,y-6.5,13.03,.54);
  }
  box(resin,s*155.5,y,13,4.23,7,2.92,.28,.09);
  for (let i=0;i<4;i++) {
    const v=y+(i-1.5)*1.08;
    curve([rubber,m,etch,red][i],[s*155.5,v,15.77],[s*159,v,22.3],
      [s*173,v,22.3],[s*177.44,v,15.88],.45);
  }
}

for (const s of all) {
  const a=s<0, id=a?"A":"B", m=a?channelA:channelB;
  const item=(name,detail,fn)=>part(name+" "+id,id,detail,fn);
  item("Antenna","L1 antenna and ground plane.  Coax carries the signal to the receiver near the recorder.",()=>antenna(s,m));
  item("Coax","The cable is shortened for display.  Cable loss, bias supply, and antenna gain require measurement.",()=>{
    strain(s,91,43,16,1,m,1.77);
    curve(rubber,[s*99,43,16],[s*111,43,16],[s*114,49,13.3],[s*126,49,13.3],1.77,20);
    strain(s,134,49,13.3,-1,m,1.77);
  });
  item("MAX-M10S","GNSS velocity and covariance over "+(a?"UART4":"USART6")+
    ".  TIM2 channel "+(a?"1":"3")+" captures the pulse edge separately.",()=>gnss(s,m));
  item("ICM-42688-P","Gyroscope and accelerometer on "+(a?"SPI4":"SPI5")+
    " with a dedicated data-ready line.  The proposed rate is 200 Hz.",()=>imu(s,m));
  item("Local PCA9615","Clock and data on I²C"+(a?"1":"2")+" convert to differential pairs for the remote sensor.",()=>{
    adapter(s*62,-43,s,m);
    harness(s,m,-43,51,4);
  });
  item("Differential cable","The 2 m option uses a pair each for clock and data, plus supply and return.  The illustrated length is compressed.",()=>{
    strain(s,79,-43,17.6,1,m,2.47);
    curve(m,[s*87,-43,17.6],[s*99,-43,17.6],[s*107,-43,17.6],[s*119,-43,17.6],2.47,20);
    strain(s,127,-43,17.6,-1,m,2.47);
  });
  item("Magnetometer support","A separate carrier illustrates the remote sensor and its adapter.  Local magnetic interference requires measurement.",()=>{
    base(s*166,-43,85,53);
    mark(m,s*166,-22.8,6.42,54,1.4);
    legend(white,s*166,-62.2,6.42,2.42,"MAG "+id);
  });
  item("Remote PCA9615","The second buffer restores the single-ended I²C clock and data at the remote board.",()=>adapter(s*144,-43,-s,m));
  item("LIS2MDL","The three-axis magnetometer uses a separate bus from its counterpart.  Magnetic corrections are planned.",()=>compass(s,m));
}

await computer();

const here=name=>new URL(name,import.meta.url);
save(here("assembly.glb"));
const viewer=readFileSync(here("viewer.html.in"),"utf8")
  .replace("@MODEL@",gzipSync(readFileSync(here("assembly.glb")),{level:9}).toString("base64"))
  .replace("@DIAGRAM@",readFileSync(here("system.svg")).toString("base64"));
writeFileSync(here("explore.html"),viewer);
