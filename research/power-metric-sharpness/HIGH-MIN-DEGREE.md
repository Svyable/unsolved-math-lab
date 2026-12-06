# Sharpness survives bipartiteness and arbitrarily high minimum degree

The optimal coefficients for both readings of WOWII #138 do not rely on the
degree-1 leaves in the double brooms. The same coefficients are sharp in
connected bipartite graphs of any fixed minimum degree r≥2, whether or not
the maximum independent set is unique.

For L≥5 take spine v₀,…,v_L. At each internal spine vertex attach one copy of
K_(r,r+1); at each end attach three disjoint copies. In each gadget join the
spine vertex (hub) to all r vertices of the smaller part A, and none of the
larger part B. The gadget has no other exterior edges. The graph is connected,
bipartite by extending the spine coloring, and has minimum degree exactly r
(attained in B).

**Square degrees.** Write t_i=3 at the ends and t_i=1 otherwise. A hub v_i
sees all (2r+1)t_i vertices of its own gadgets; it sees the smaller-part
vertices of neighboring hubs' gadgets plus all spine vertices within two
steps. Therefore endpoint degree is 7r+5, the two adjacent spine vertices
have square degree 6r+4, and other spine vertices have square degree 4r+5.
An A-vertex sees all other A vertices at its own hub (via that hub), the B
vertices in its own gadget, its hub and that hub's spine neighbors. Its square
degree is at most 4r+2. A B-vertex sees the other B vertices of its gadget,
its A-vertices, and its hub, so has square degree 2r+1. The maximum-degree
vertices of G² are exactly v₀ and v_L. Their distances are d=L and
D=ceil(L/2).

**Induced paths.** A path contained in a gadget has at most three vertices.
A path visiting the spine uses a contiguous segment of it and can extend
into a gadget only at each end. After leaving the hub it can use at most
two further vertices (a third would be in A and give a chord to the hub).
Even a path meeting the spine in only one hub obeys this bound. Using B–A
at each end of the full spine gives an induced path of order L+5. Thus
p(G)=L+5.

**Independent sets.** For any choice on the spine, B is the unique
maximum independent set in each gadget (the larger bipartition side).
Choosing B in all gadgets does not constrain the spine. Hence uniqueness
is exactly uniqueness on the path of order L+1, i.e. L even.

For either parity of L, p/d tends to 1 and p/D tends to 2, as required.
In particular for even L≥12, p=L+5 < 3L/2, giving both-reading
counterexamples of arbitrarily high minimum degree. No claim of priority
for this variant; the original in both readings was already refuted
by the FunSearch report cited in the main note.

The independent Python replay checks the bipartition, minimum degree, exact
square-maximizing set, the two distances and longest induced path on 24
members. Uniqueness and the all-parameter statement are proved above,
not inferred from the finite check.

    python3 dense_bipartite.py | diff -u bipartite-expected.json -
