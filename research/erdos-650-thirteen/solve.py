"""Exact real-linear relaxation of minimal Hall failures for the length-3N variant.
Requires Z3 (CLI, or libz3). Solver results are computational, not Lean certificates.
"""
import argparse
import ctypes as C
import ctypes.util
import hashlib
import itertools
from pathlib import Path
import shutil
import subprocess

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def profiles(s):
    return [(l,m,s-1-l-m) for l in range(1,s) for m in range(1,s)
            if s-1-l-m>=1 and l*m>=s and m*(s-1-l-m)+1>=s]

def system(l,m,r,s,steps=(-1,2,3),distinct=True,timeout=60000,proof=False):
    n=l+m+r
    p=[f'p{i}' for i in range(n)]
    E=list(itertools.product(range(l),range(l,l+m)))
    es=[f'e{i}_{j}' for i,j in E]
    a=[f'(set-option :timeout {timeout})','(set-logic QF_LRA)']
    if proof:
        a.insert(0,'(set-option :produce-proofs true)')
    def ass(x):
        a.append('(assert '+x+')')
    for v in p:
        a.append(f'(declare-const {v} Real)')
    for v in es:
        a.append(f'(declare-const {v} Bool)')
    ass(f'(and (> {p[0]} 0) (< {p[-1]} 3))')
    for u,v in zip(p,p[1:]):
        ass(f'(< {u} {v})')
    for i,v in enumerate(p):
        lo=0 if i<l else 1 if i<l+m else 2
        ass(f'(and (> {v} {lo}) (<= {v} {lo+1}))')
    ass('(>= (+ '+' '.join(f'(ite {e} 1 0)' for e in es)+f') {s})')
    ds=[]
    for (i,j),e in zip(E,es):
        d=f'(- {p[j]} {p[i]})'
        ds.append(d)
        ass(f'(=> {e} (<= {d} 1))')
        for k in steps:
            if k in (0,1):
                continue
            kk=str(k) if k>=0 else f'(- {-k})'
            q=f'(+ {p[i]} (* {kk} {d}))'
            ass(f'(=> {e} (or (<= {q} 0) (>= {q} 3) '+' '.join(f'(= {q} {v})' for v in p)+'))')
    if distinct:
        for i,j in itertools.combinations(range(len(E)),2):
            ass(f'(=> (and {es[i]} {es[j]}) (distinct {ds[i]} {ds[j]}))')
    for e,d in zip(es,ds):
        choices=[f'(= {d} (- {p[j]} {p[i]}))' for i in range(l,l+m) for j in range(l+m,n)]
        # Missing right pair only for modulus N, when the second cut is itself a multiple.
        choices.append(f'(and (= {d} 1) (= {p[l+m-1]} 2))')
        ass(f'(=> {e} (or '+' '.join(choices)+'))')
    return '\n'.join(a)+'\n(check-sat)\n'+('(get-proof)\n' if proof else '')

class Solver:
    def __init__(self):
        self.cli=shutil.which('z3')
        if self.cli:
            self.version=subprocess.check_output([self.cli,'-version'],text=True).strip()
            return
        self.z=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
        for name,args,ret in [
            ('Z3_mk_config',[],C.c_void_p),('Z3_mk_context',[C.c_void_p],C.c_void_p),
            ('Z3_del_config',[C.c_void_p],None),('Z3_del_context',[C.c_void_p],None),
            ('Z3_eval_smtlib2_string',[C.c_void_p,C.c_char_p],C.c_char_p),
            ('Z3_get_full_version',[],C.c_char_p)]:
            f=getattr(self.z,name)
            f.argtypes=args
            f.restype=ret
        self.version=self.z.Z3_get_full_version().decode()
    def run(self,source):
        if self.cli:
            proc=subprocess.run([self.cli,'-in','-smt2'],input=source,text=True,capture_output=True,check=True)
            return proc.stdout
        cfg=self.z.Z3_mk_config()
        ctx=self.z.Z3_mk_context(cfg)
        self.z.Z3_del_config(cfg)
        try:
            return self.z.Z3_eval_smtlib2_string(ctx,source.encode()).decode()
        finally:
            self.z.Z3_del_context(ctx)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--max',type=int,default=13)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--proof',action='store_true',help='Generate solver proof objects after UNSAT; not independently checked.')
    args=ap.parse_args()
    require(10<=args.max<=20,'supported maximum 10..20')
    solver=Solver()
    print('Z3',solver.version,flush=True)
    require([len(profiles(s)) for s in range(1,14)]==[0]*9+[1,3,7,10],'profile coverage')
    # Deliberately weakened necessary system: dropping progression closure admits models.
    for l,m,r in [(2,5,2),(2,6,2),(3,4,3)]:
        s=l+m+r+1
        require(solver.run(system(l,m,r,s,steps=())).splitlines()[0]=='sat','closure deletion falsifier')
    # Positive model for an actual nondeficient single modulus a=N, with x a multiple of N.
    # Normalized positions 1 and 2; the endpoints 0 and 3 must NOT be required.
    require(solver.run(system(1,1,0,1)).splitlines()[0]=='sat','open endpoint boundary')
    total=0
    unresolved=[]
    for s in range(1,args.max+1):
        for l,m,r in profiles(s):
            name=f's{s}-l{l}-m{m}-r{r}'
            source=system(l,m,r,s)
            digest=hashlib.sha256(source.encode()).hexdigest()
            raw=solver.run(source)
            verdict=raw.splitlines()[0]
            print(name,verdict,digest,flush=True)
            if args.output:
                args.output.mkdir(parents=True,exist_ok=True)
                (args.output/(name+'.smt2')).write_text(source)
                (args.output/(name+'.result.txt')).write_text(raw)
            if verdict!='unsat':
                unresolved.append((name,verdict))
                continue
            total+=1
            if args.proof:
                require(args.output is not None,'--proof requires --output')
                proof_source=system(l,m,r,s,proof=True)
                proof=solver.run(proof_source)
                require(proof.startswith('unsat\n') and len(proof)>10,'proof generation failed')
                (args.output/(name+'.proof.smt2')).write_text(proof_source)
                (args.output/(name+'.proof.txt')).write_text(proof)
    print('UNSAT profiles:',total,'unresolved:',unresolved,flush=True)
    require(not unresolved,'one or more profiles remain unresolved')
if __name__=='__main__':
    main()
