function replay(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const hits=(k,N,a)=>{let t=Math.floor(k/a)+1;const r=[];while(a*t<k+3*N)r.push(a*t++);return r};
 const common=(k,N,a,b)=>hits(k,N,a).filter(x=>x%b===0);
 let windows=0,pairs=0,exceptional=0,central=0;
 for(let N=1;N<=60;N++)for(let k=0;k<=6*N;k++){
   const A=Array.from({length:N},(_,i)=>i+1).filter(a=>3*a>2*N);
   const deg=new Map(A.map(a=>[a,0]));
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
     const a=A[i],b=A[j],H=common(k,N,a,b);pairs++;
     check(H.length<=2,"triple shared");
     if(H.length===2){
       exceptional++;deg.set(a,deg.get(a)+1);deg.set(b,deg.get(b)+1);
       check(4*a===3*b&&H[1]-H[0]===4*a,"4:3 exact");
       check(3*H[0]<3*k+N&&3*H[1]>3*k+8*N,"outer strip");
     }
     if(H.some(x=>3*k+N<=3*x&&3*x<=3*k+8*N)){central++;check(H.length===1,"central common");}
   }
   check([...deg.values()].every(d=>d<=1),"fork");
   windows++;
 }
 check(JSON.stringify(common(35,13,9,12))==="[36,72]","positive");
 check(common(23,12,8,12).length===2&&4*8!==3*12,"boundary");
 check(common(23,11,6,8).length===2&&common(23,11,6,9).length===2,"half-band fork");
 check(common(0,1,1,1).length===2,"unit boundary");
 return {windows,pairs,exceptional,central};
}
console.log(JSON.stringify(replay()));
