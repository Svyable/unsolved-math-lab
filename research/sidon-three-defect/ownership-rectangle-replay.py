#!/usr/bin/env python3
"""Exact finite replay; not a proof of the asymptotic rigidity step."""
import argparse
import itertools
import json

def sidon_sets(n):
    # Normalize both ambient endpoints to marks; complete within this scope.
    def visit(a, ds, start):
        if len(a) >= 6:
            yield tuple(a)
        for x in range(start, n-1):
            new = {x-y for y in a if y < x} | {n-1-x}
            if len(new) != len(a) or new & ds:
                continue
            yield from visit(a[:-1]+[x,n-1], ds | new, x+1)
    yield from visit([0,n-1], {n-1}, 1)

def matchings(edges):
    def rec(i, used, picked):
        if i == len(edges):
            if len(picked) >= 2:
                yield tuple(picked)
            return
        yield from rec(i+1, used, picked)
        x,y = edges[i]
        if x not in used and y not in used:
            yield from rec(i+1, used | {x,y}, picked+[edges[i]])
    yield from rec(0,set(),[])

def run(max_n):
    c = dict(sidon_sets=0, partitions=0, ownership_graphs=0, selected_matchings=0,
             pure_matching_cases=0, pair_rectangles=0, span_budget_checks=0,
             seam_cross_slots=0, separated_rectangles=0, nonseparated_rectangles=0,
             zero_translation_tests=0, zero_translation_witnesses=0,
             correction_necessary=0, tight_budget=0)
    witnesses = {}
    max_ratio = (0,1)
    for n in range(2,max_n+1):
        for a in sidon_sets(n):
            c['sidon_sets']+=1
            ds = [y-x for x,y in itertools.combinations(a,2)]
            assert len(ds)==len(set(ds))
            for l in range(1,len(a)-4):
                for r in range(1,len(a)-l-3):
                    L,B,R=a[:l],a[l:len(a)-r],a[len(a)-r:]
                    assert len(B)>=4
                    c['partitions']+=1
                    bs=set(B)
                    outside={y-x for x,y in itertools.combinations(a,2)
                             if x not in bs or y not in bs}
                    seam={n+x-y for x in L for y in R}
                    edges=[(x,y) for x,y in itertools.combinations(B,2) if y-x in seam]
                    if len(edges)<2: continue
                    c['ownership_graphs']+=1
                    pure=len({z for e in edges for z in e})==2*len(edges)
                    for sel in matchings(edges):
                        c['selected_matchings']+=1
                        if pure: c['pure_matching_cases']+=1
                        partner={x:y for e in sel for x,y in (e,e[::-1])}
                        extra={y-x for x,y in edges if partner.get(x,x)!=y}
                        records=[]
                        info=dict(N=n,A=a,L=L,B=B,R=R,selected=sel,all_edges=edges)
                        for e,f in itertools.combinations(sorted(sel),2):
                            x,y=e; u,v=f
                            assert x<u and len({x,y,u,v})==4
                            span=max(y,v)-x
                            slots=[abs(q-p) for p in e for q in f]
                            assert len(set(slots))==4
                            assert not set(slots)&outside
                            for d in slots:
                                if d in seam:
                                    assert d in extra and not pure
                                    c['seam_cross_slots']+=1
                                    witnesses.setdefault('extra_seam_cross_slot',dict(info,slot=d))
                            c['pair_rectangles']+=1
                            records.append((span,slots))
                            if y<u:
                                c['separated_rectangles']+=1
                                t=u-y; d1=y-x; d2=v-u
                                assert set(slots)=={t,t+d1,t+d2,t+d1+d2}
                                if pure:
                                    assert not set(slots)&seam
                                    witnesses.setdefault('pure_separated',dict(info,slots=slots))
                            else:
                                c['nonseparated_rectangles']+=1
                                if pure:
                                    d1=y-x; d2=v-u
                                    # Is separation possible anywhere with these lengths at
                                    # the same or wider window, ignoring individual mark positions?
                                    for H in sorted({span,n-1,d1+d2+1}):
                                        if not d1+d2<H<=n-1: continue
                                        c['zero_translation_tests']+=1
                                        candidates=[t for t in range(1,H-d1-d2+1)
                                            if not {t,t+d1,t+d2,t+d1+d2}&(outside|seam)]
                                        if not candidates:
                                            c['zero_translation_witnesses']+=1
                                            witnesses.setdefault('mask_forbids_separation',
                                                dict(info,H=H,lengths=[d1,d2],slots=slots,
                                                     masked=sorted((outside|seam)&set(range(1,H+1)))))
                        all_slots=[d for _,ss in records for d in ss]
                        assert len(all_slots)==len(set(all_slots))
                        for H in sorted({span for span,_ in records}|{n-1}):
                            P=sum(span<=H for span,_ in records)
                            avail=set(range(1,H+1))-(outside|seam)
                            ext={d for d in extra if d<=H}
                            assert 4*P<=len(avail)+len(ext)
                            if pure: assert 4*P<=len(avail)
                            if 4*P>len(avail):
                                c['correction_necessary']+=1
                                witnesses.setdefault('branch_correction_necessary',
                                    dict(info,H=H,P=P,available=sorted(avail),extra=sorted(ext)))
                            if 4*P==len(avail)+len(ext):
                                c['tight_budget']+=1
                            if (len(avail)+len(ext))*max_ratio[0]<4*P*max_ratio[1]:
                                max_ratio=(4*P,len(avail)+len(ext))
                            c['span_budget_checks']+=1
    # Nonvacuous branching case beyond the exhaustive small-N range.
    n=300
    a=(0,100,101,106,125,281,295,299)
    L,B,R=a[:1],a[1:5],a[5:]
    ds=[y-x for x,y in itertools.combinations(a,2)]
    assert len(ds)==len(set(ds))
    seam={n+x-y for x in L for y in R}
    edges=[(x,y) for x,y in itertools.combinations(B,2) if y-x in seam]
    assert edges==[(100,101),(101,106),(106,125)]
    sel=[edges[0],edges[2]]
    cross={abs(q-p) for p in sel[0] for q in sel[1]}
    assert cross&seam=={5}
    outside={y-x for x,y in itertools.combinations(a,2) if x not in B or y not in B}
    assert not cross&outside
    witnesses['branching_fixture']=dict(N=n,A=a,L=L,B=B,R=R,all_edges=edges,selected=sel,
                                        cross_slots=sorted(cross),extra_seam_slot=5)
    return dict(scope=f'2 <= N <= {max_n}; 0,N-1 in A; all valid sorted partitions with |B|>=4; all selected matchings with >=2 edges',counts=c,max_budget_ratio=list(max_ratio),witnesses=witnesses)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-n',type=int,default=32)
    args=p.parse_args()
    print(json.dumps(run(args.max_n),indent=2,sort_keys=True))
