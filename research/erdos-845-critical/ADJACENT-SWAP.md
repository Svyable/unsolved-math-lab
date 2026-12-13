# Adjacent-swap local gap bridge

Status: candidate Lean source until exact-head CI. The donor local residue theorem at 0af52a9b7bb26db747f80deadf5faa6697bf7e59 is independently certified; this stacked branch preserves its snapshot.

For a strictly increasing finite list of integer weights with consecutive differences <=B, every integer target between the sum of an initial fixed-cardinality bitword and the packed suffix sum has a fixed-cardinality subset sum in [target,target+B]. The proof moves one adjacent 10 to 01. If no such move exists the bitword is packed; length and selected count then uniquely determine it. Each swap increases the ordinary integer sum by a positive integer <=B, so induction on the remaining integer distance proves the crossing theorem without an assumed path.

The residue version assumes the actual sorted weights are multiples of M and an initial offset A has the reserved residue. It preserves both the number of summands and the congruence. This supplies the finite combinatorial part of the log-log gap proof in LOCAL-FRONTIER.md. It does not discharge sorting/transport of the arithmetic window, uniform irrational-rotation gaps or the endpoint bracketing. It is not itself a novel priority claim about adjacent swaps.

Independent exhaustive checker compares each actual swap path to enumeration of fixed-size subsets (including negative signed weights), checks every intervening integer target and a sharp failure when no adjacent gap control is supplied. Exact counts are reported by CI; no local Lean compiler available. No full log-log theorem certification is claimed.
