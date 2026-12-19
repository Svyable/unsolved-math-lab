# A repair triangle is determined by its unused summands

Written finite reconstruction, with exact controls; not Lean and not a new Erdős #30 coefficient. Follow-up to [CentralRepairCycle.lean](CentralRepairCycle.lean).

Let A be an integer Sidon set, x not in A. For an oriented three-cycle of ordinary repair conflicts write the parent sequence a,b,c, so the unused summands opposite the three parent-to-child edges are u=x+a-b, v=x+b-c, w=x+c-a. All three belong to A. They are distinct: equal nonzero directed differences would identify their ordered endpoint pairs.

**Exact projection.** The unordered spare triple {u,v,w} determines both x and the oriented cycle up to rotation. Sum the equations to recover x=(u+v+w)/3. For each spare s, read the unique ordered pair of distinct A-marks with difference s-x. These three pairs form the entire oriented cycle. Conversely, an unordered three-subset of A works exactly when its average is an integer outside A, all three differences are represented, and their three directed edges form one directed three-cycle. This last check is necessary: representability of three differences alone does not require their endpoints to meet.

Thus across every vacant hole there are at most as many repair triangles as three-subsets of A with sum divisible by 3. The compression is in the cross-hole index, not an improved estimate at any one hole. The same reconstruction works for an oriented simple cycle of any length k ≥ 3, replacing the average by sum/k and testing that all directed edges form a single cycle.

**Two-spare projection fails.** The Sidon set A={0,1,3,7,12,20} has spare triple {0,7,20} at x=9 with edges (3,12),(1,3),(12,1) and spare triple {7,12,20} at x=13 with edges (1,7),(0,1),(7,0). They share the same pair {7,20} but belong to different holes. This falsifies a global charging scheme that budgets at one triangle per spare pair. Every unordered pair sum of A, including doubles, is distinct.

**Exact controls.** Enumerate all Sidon subsets of [0,24] containing 0 (extend in increasing order, rejecting repeated unordered pair sums). For every vacant hole and unordered three-subset of marks with that average, reconstruct the ordered differences and check both cyclic orderings. The scan covered 6,896 sets of size at least 3 and 1,302 triangles; no spare triple paid twice within a set. It found the two-spare falsifier above. The algebraic proof, not the scan, gives the unrestricted reconstruction.

**Next task for Muse.** Start a density estimate on the full spare triple (or full spare cycle), not a one-use pair budget. The exact remaining question is whether the single-cycle endpoint condition forces sublinear odd-cycle mass in near-extremal repair holes. Do not infer it from this injection.
