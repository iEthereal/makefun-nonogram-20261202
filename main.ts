import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input', O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
function automaton(clues,n){
  const z=[],o=[];let s=0;z[0]=0;o[0]=-1;
  for(const k of clues){for(let j=0;j<k;j++){o[s]=s+1;s++;z[s]=-1;o[s]=-1;}z[s]=s+1;s++;z[s]=s;o[s]=-1;}
  const S=s+1, F=new Float64Array((n+1)*S),B=new Float64Array((n+1)*S);
  return {z,o,S,F,B,end:s,alt:clues.length?s-1:s,n};
}
function solve(w,h,clues,budget){
  const L=clues.map((c,i)=>automaton(c,i<h?w:h));
  const indexes=L.map((_,i)=>Array.from({length:i<h?w:h},(_,j)=>i<h?i*w+j:j*w+i-h));
  const n=w*h;let work=0,best=new Int8Array(n).fill(-1),most=0,exhausted=false,nodes=0;
  function line(k,g,p,other=null){
    const {z,o,S,F,B,end,alt,n:m}=L[k], ix=indexes[k];
    work+=m*S;
    if(work>budget){exhausted=true;return -2;}
    F.fill(0);B.fill(0);F[0]=1;B[m*S+end]=1;B[m*S+alt]=1;
    for(let i=0;i<m;i++){
      const a=i*S,b=a+S,v=g[ix[i]],q=other&&v<0?Math.min(.995,Math.max(.005,other[ix[i]])):.5;
      for(let j=0;j<S;j++){
        const x=F[a+j];if(!x)continue;
        if(v!==1&&z[j]>=0)F[b+z[j]]+=x*(other&&v<0?1-q:1);
        if(v!==0&&o[j]>=0)F[b+o[j]]+=x*(other&&v<0?q:1);
      }
    }
    const total=F[m*S+end]+(alt===end?0:F[m*S+alt]);if(!total)return -1;
    for(let i=m-1;i>=0;i--){
      const a=i*S,b=a+S,v=g[ix[i]],q=other&&v<0?Math.min(.995,Math.max(.005,other[ix[i]])):.5;
      for(let j=0;j<S;j++)B[a+j]=(v!==1&&z[j]>=0?B[b+z[j]]*(other&&v<0?1-q:1):0)+(v!==0&&o[j]>=0?B[b+o[j]]*(other&&v<0?q:1):0);
    }
    for(let i=0;i<m;i++){
      const x=ix[i],v=g[x];if(v>=0){p[x]=v;continue;}
      let yes=0,no=0,a=i*S,b=a+S;
      for(let j=0;j<S;j++){const f=F[a+j];if(f){if(o[j]>=0)yes+=f*B[b+o[j]];if(z[j]>=0)no+=f*B[b+z[j]];}}
      p[x]=!yes?0:!no?1:yes/(yes+no);
    }
    return 0;
  }
  function propagate(g,pr,pc,initial){
    const q=[...initial], queued=new Uint8Array(h+w);for(const k of q)queued[k]=1;
    for(let t=0;t<q.length;t++){
      const k=q[t];queued[k]=0;const p=k<h?pr:pc,r=line(k,g,p,k<h?pc:pr);if(r<0)return r;
      for(const x of indexes[k])if(g[x]<0&&(p[x]===0||p[x]===1)){
        g[x]=p[x];const other=k<h?h+x%w:Math.floor(x/w);
        if(!queued[other]){queued[other]=1;q.push(other);}
      }
    }
    return 0;
  }
  function dfs(g,pr,pc,initial,depth){
    if(exhausted||depth>1400)return null;
    nodes++;const r=propagate(g,pr,pc,initial);if(r<0)return null;
    if(Math.max(w,h)>30&&(depth===0||depth%12===0)){for(let i=0;i<(depth===0?8:2);i++){for(let k=0;k<h+w;k++){if(indexes[k].some(x=>g[x]<0)&&line(k,g,k<h?pr:pc,k<h?pc:pr)<0)return null;}}}
    let assigned=0,pick=-1,conf=-1,pref=0;
    for(let x=0;x<n;x++){
      if(g[x]>=0){assigned++;continue;}
      const a=pr[x],b=pc[x], y=a*b, z=(1-a)*(1-b);
      const p=y/(y+z||1);const c=Math.abs(p-.5);
      if(c>conf){conf=c;pick=x;pref=p>=.5?1:0;}
    }
    if(assigned>most){most=assigned;best=g.slice();}
    if(pick<0)return g;
    for(const v of [pref,1-pref]){
      if(exhausted)break;
      const next=g.slice(),r=pr.slice(),c=pc.slice();next[pick]=v;
      const ans=dfs(next,r,c,[Math.floor(pick/w),h+pick%w],depth+1);if(ans)return ans;
    }
    return null;
  }
  const result=dfs(new Int8Array(n).fill(-1),new Float64Array(n).fill(.5),new Float64Array(n).fill(.5),L.map((_,i)=>i),0);
  return {grid:result??best,work,solved:!!result};
}
const ids=readdirSync(I).sort();let remaining=2400000000;
for(const [index,id] of ids.entries()){
  const lines=readFileSync(join(I,id,'puzzle.txt'),'utf8').trimEnd().split(/\r?\n/);
  const [w,h]=lines[0].trim().split(/\s+/).map(Number);
  const clues=lines.slice(1,1+w+h).map(s=>s.trim().split(/\s+/).map(Number).filter(x=>x>0));
  const cap=Math.max(1,Math.min(Math.max(w,h)<=30?24000000:1100000000,remaining-24000000*(ids.length-index-1)));
  const {grid:cells,work}=solve(w,h,clues,cap);remaining-=Math.min(work,cap);
  const rows=Array.from({length:h},(_,y)=>Array.from(cells.subarray(y*w,(y+1)*w),x=>x===1?'#':'.').join(''));
  mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),rows.join('\n')+'\n');
}