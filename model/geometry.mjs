import {writeFileSync} from "node:fs";

const add = (a,b) => a.map((v,i) => v+b[i]);
const sub = (a,b) => a.map((v,i) => v-b[i]);
const mul = (a,s) => a.map(v => v*s);
const cross = ([x,y,z],[u,v,w]) => [y*w-z*v,z*u-x*w,x*v-y*u];
const unit = a => mul(a,1/Math.hypot(...a));
const tau = 2*Math.PI;

const nodes = [], meshes = [], materials = [], accessors = [], bufferViews = [], buffers = [];
let primitives, pose, length = 0;

export function material(name, hex, metallicFactor=0, roughnessFactor=.5) {
  const color = hex.match(/../g).map(v => parseInt(v,16)/255);
  const linear = color.map(x => x <= .04045 ? x/12.92 : ((x+.055)/1.055)**2.4);
  return materials.push({name, pbrMetallicRoughness: {
    baseColorFactor: [...linear,1], metallicFactor, roughnessFactor
  }})-1;
}

function accessor(values, kind, min, max) {
  const data = Buffer.alloc(4*values.length);
  values.forEach((v,i) => {
    if (!Number.isFinite(v)) throw new Error("Invalid mesh value");
    if (kind === "VEC3") data.writeFloatLE(v,4*i);
    else data.writeUInt32LE(v,4*i);
  });
  const view = bufferViews.push({buffer:0, byteLength:data.length, byteOffset:length,
    target:kind === "VEC3" ? 34962 : 34963})-1;
  length += data.length;
  buffers.push(data);
  return accessors.push({bufferView:view, componentType:kind === "VEC3" ? 5126 : 5125,
    type:kind, count:values.length/(kind === "VEC3" ? 3 : 1), min, max})-1;
}

export function part(name, channel, description, build, placement=null) {
  pose=placement;
  if (nodes.some(n => n.name === name)) throw new Error("Duplicate name: "+name);
  primitives = new Map();
  build();
  const groups = [];
  for (const [material,p] of primitives) {
    const min = [Infinity,Infinity,Infinity], max = min.map(x => -x);
    p.pos.forEach((x,i) => {
      min[i%3] = Math.min(min[i%3],Math.fround(x));
      max[i%3] = Math.max(max[i%3],Math.fround(x));
    });
    groups.push({material, attributes:{
      POSITION:accessor(p.pos,"VEC3",min,max), NORMAL:accessor(p.norm,"VEC3")
    },indices:accessor(p.idx,"SCALAR")});
  }
  const mesh = meshes.push({name,primitives:groups})-1;
  nodes.push({name,mesh,extras:{channel,description}});
}

export function save(file) {
  const gltf = {
    asset:{version:"2.0", generator:"IMU recorder assembly"},
    scene:0, scenes:[{name:"Recorder and offline replay",nodes:nodes.map((_,i) => i)}],
    nodes, meshes, materials, accessors, bufferViews, buffers:[{byteLength:length}]
  };
  const raw = Buffer.from(JSON.stringify(gltf));
  const json = Buffer.concat([raw,Buffer.alloc((4-raw.length%4)%4,32)]);
  function words(...xs) {
    const b = Buffer.alloc(4*xs.length);
    xs.forEach((x,i) => b.writeUInt32LE(x,i*4));
    return b;
  }
  const header = words(0x46546c67,2,28+json.length+length,json.length,0x4e4f534a);
  writeFileSync(file, Buffer.concat([header,json,words(length,0x004e4942),...buffers]));
}

function surface(m) {
  if (!materials[m]) throw new Error("Missing material");
  if (!primitives.has(m)) primitives.set(m,{pos:[],norm:[],idx:[]});
  return primitives.get(m);
}

function vertex(p,v,n) {
  const [x,y,z]=pose?pose(v,true):v;
  const [a,b,c]=pose?pose(n,false):n;
  p.pos.push(x/1000,z/1000,-y/1000);
  p.norm.push(a,c,-b);
  return p.pos.length/3-1;
}

function face(m,vs,n) {
  const p = surface(m);
  const i = p.pos.length/3;
  for (const v of vs) vertex(p,v,n);
  if (vs.length<=4) {
    for (let j=2;j<vs.length;j++) p.idx.push(i,i+j-1,i+j);
  } else {
    const mid=vertex(p,mul(vs.reduce(add),1/vs.length),n);
    for (let j=0;j<vs.length;j++) p.idx.push(mid,i+j,i+(j+1)%vs.length);
  }
}

function band(m,a,b,na=null,nb=na) {
  const p=surface(m);
  for (let i=0;i<a.length;i++) {
    const j=(i+1)%a.length;
    if (!na) {
      const n=unit(cross(sub(a[j],a[i]),sub(b[i],a[i])));
      face(m,[a[i],a[j],b[j],b[i]],n);
    } else {
      const k=vertex(p,a[i],na[i]);
      vertex(p,b[i],nb[i]);
      const h=j ? k+2 : k-2*i;
      p.idx.push(k,h,h+1,k,h+1,k+1);
    }
  }
}

// Dimensions in mm.  The base is at z.  Rounded edges follow concentric outlines.
export function box(m,x,y,z,w,d,h,r=0,bevel=0) {
  const ring=(level,inset) => {
    const a=w/2-inset, b=d/2-inset;
    if (!r) return [[-a,-b],[a,-b],[a,b],[-a,b]].map(([u,v])=>[x+u,y+v,level]);
    const vs=[], radius=Math.min(r,w/2-.001,d/2-.001)-inset;
    if (radius<=0) throw new Error("Box bevel exceeds corner radius");
    const steps=r>3?8:4;
    for(let i=0;i<4;i++) for(let j=0;j<=steps;j++) {
      const t=tau*(i+j/steps)/4;
      vs.push([x+(i===0||i===3?1:-1)*(a-radius)+radius*Math.cos(t),
        y+(i<2?1:-1)*(b-radius)+radius*Math.sin(t),level]);
    }
    return vs;
  };
  const a=ring(z,bevel), b=ring(z+h,bevel);
  face(m,a.slice().reverse(),[0,0,-1]);
  face(m,b,[0,0,1]);
  if (!bevel) band(m,a,b);
  else {
    if (2*bevel>=h) throw new Error("Box bevel exceeds height");
    const low=ring(z+bevel,0), high=ring(z+h-bevel,0);
    band(m,a,low); band(m,low,high); band(m,high,b);
  }
}

export function tube(m,path,r,segments=12) {
  let last, prev, up;
  for(let i=0;i<path.length;i++) {
    const dir=unit(sub(path[Math.min(i+1,path.length-1)],path[Math.max(i-1,0)]));
    if (!up) up=Math.abs(dir[2])>.95 ? [1,0,0] : [0,0,1];
    const u=unit(cross(up,dir));
    up=cross(dir,u);
    const nn=Array.from({length:segments},(_,k) => {
      const a=tau*k/segments;
      return add(mul(u,Math.cos(a)),mul(up,Math.sin(a)));
    });
    const row=nn.map(n => add(path[i],mul(n,r)));
    if (last) band(m,last,row,segments<=8 ? null : prev,nn);
    else face(m,row.slice().reverse(),mul(dir,-1));
    if (i===path.length-1) face(m,row,dir);
    last=row;
    prev=nn;
  }
}

export function cylinder(m,x,y,z,r,h,n=20) {
  tube(m,[[x,y,z],[x,y,z+h]],r,n);
}

export function curve(m,a,b,c,d,r,segments=12) {
  const path=Array.from({length:33},(_,i)=>{
    const t=i/32,u=1-t;
    return a.map((x,j)=>u**3*x+3*t*u**2*b[j]+3*t*t*u*c[j]+t**3*d[j]);
  });
  tube(m,path,r,segments);
}

export function mark(m,x,y,z,length,width,angle=0) {
  const c=Math.cos(angle), s=Math.sin(angle);
  face(m,[[-1,-1],[1,-1],[1,1],[-1,1]].map(([i,j])=>
    [x+(length*i*c-width*j*s)/2,y+(length*i*s+width*j*c)/2,z]),[0,0,1]);
}

export function dot(m,x,y,z,r,n=12) {
  face(m, Array.from({length:n},(_,i) =>
    [x+r*Math.cos(tau*i/n),y+r*Math.sin(tau*i/n),z]),[0,0,1]);
}

const glyphs = {
  ".":"2021", m:"0004142320 2324344340", s:"4414031232413000",
  A:"000516364540 0343", B:"00063645443303 3342413000", C:"4536160501103041",
  D:"00063645413000", E:"46060040 0333", F:"460600 0333", G:"45361605011030414323",
  H:"0006 0343 4640", I:"0646 2620 0040", J:"064641301001", K:"0600 0246 1340",
  L:"060040", M:"0006234640", N:"00064046", O:"103041453616050110", P:"00063645443303",
  Q:"103041453616050110 2240", R:"00063645443303 2340", S:"453616050413334241301001",
  T:"0646 2620", U:"060110304146", V:"0603204346", W:"0600234046",
  X:"0046 0640", Y:"062346 2320", Z:"06460040", "-":"0343", "/":"0046",
  0:"103041453616050110 0135", 1:"052620 1040", 2:"0516364544010040",
  3:"064623334241301001", 4:"3036 360242", 5:"460604344341301001",
  6:"4536160501103041423303", 7:"064610", 8:"1030414233130405163645443313020110",
  9:"011030414536160504133343", " ":""
};

export function legend(m,x,y,z,height,text) {
  const unit=height/6;
  for (const [i,char] of Array.from(text).entries()) {
    const origin=x+((i-(text.length-1)/2)*6.2-2)*unit;
    for (const path of glyphs[char].split(" ")) {
      for (let j=0;j+3<path.length;j+=2) {
        const [a,b,c,d]=path.slice(j,j+4).split("").map(Number);
        const l=Math.hypot(a-c,b-d);
        mark(m,origin+(a+c)*unit/2,y+(b+d-6)*unit/2,z,(l+.65)*unit,
          .86*unit,Math.atan2(d-b,c-a));
      }
    }
  }
}

export function turned(m,x,y,profile,smooth=false,n=80) {
  const ring=([r,h])=>Array.from({length:n},(_,i)=>
    [x+r*Math.cos(tau*i/n),y+r*Math.sin(tau*i/n),h]);
  const rows=profile.map(ring);
  face(m,rows[0].slice().reverse(),[0,0,-1]);
  const normal=([dr,dz])=>Array.from({length:n},(_,j)=>
    unit([dz*Math.cos(tau*j/n),dz*Math.sin(tau*j/n),-dr]));
  const slope=profile.slice(1).map((v,i)=>unit(sub(v,profile[i])));
  let prev=normal(slope[0]);
  for(let i=1;i<rows.length;i++) {
    const flat=normal(slope[i-1]);
    const next=normal(add(slope[i-1],slope[i]??[-1,0]));
    band(m,rows[i-1],rows[i],smooth?prev:flat,smooth?next:flat);
    prev=next;
  }
  face(m,rows.at(-1),[0,0,1]);
}
