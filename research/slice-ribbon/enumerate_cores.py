"""Enumerate projected band cores only; no surgery or unlink recognition."""
from collections import defaultdict
from pathlib import Path
import json

def compute(pd, max_encounters=8):
    occurrences = defaultdict(list)
    for v, row in enumerate(pd):
        if len(row) != 4:
            raise ValueError("each PD crossing needs four ends")
        for k, label in enumerate(row):
            occurrences[label].append(4*v+k)
    assert all(len(ends)==2 for ends in occurrences.values())
    across = {}
    for a,b in occurrences.values():
        across[a], across[b] = b,a
    face = {}
    nf = 0
    for seed in across:
        if seed in face:
            continue
        p = seed
        while p not in face:
            face[p] = nf
            q = across[p]
            p = q//4*4+(q+1)%4
        assert p == seed
        nf += 1
    assert len(pd)-len(occurrences)+nf == 2
    arc_faces = {}
    face_arcs = defaultdict(set)
    for label, (a,b) in occurrences.items():
        u,v=face[a],face[b]
        assert u!=v
        arc_faces[label] = (u,v)
        face_arcs[u].add(label)
        face_arcs[v].add(label)
    counts=[0]*(max_encounters+1)
    def dfs(s, t, arcs, faces):
        if len(arcs)>1 and t>s:
            counts[len(arcs)]+=1
        if len(arcs)==max_encounters:
            return
        for f in arc_faces[t]:
            if f in faces:
                continue
            for k in face_arcs[f]-arcs:
                dfs(s,k,arcs|{k},faces|{f})
    for s in occurrences:
        dfs(s,s,{s},set())
    return counts[2:], sum(n*(1<<i) for i,n in enumerate(counts[2:]))

if __name__ == "__main__":
    for name in ("18nh_00000601.json", "gst-figure2.json"):
        data=json.loads(Path(__file__).with_name(name).read_text())
        counts,decorated=compute(data["pd"])
        assert counts==data["expected_counts_for_2_through_8_encounters"], counts
        assert decorated==data["expected_decorated_cores"], decorated
        print(f"{name}: counts={counts}; paths={sum(counts)}; decorated_cores={decorated}")
