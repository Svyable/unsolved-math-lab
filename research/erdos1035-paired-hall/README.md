# Paired witnesses for finite Hall certificates

Source: section 1 of [Davis's written Erdős #1035 argument](https://itsdavis.com/solved-conjectures/results/erdos-1035-spanning-hypercube/proof/).
This is an independent formalization of its deterministic finish, with arbitrary finite candidate lists and aggregate cut inequalities. No claim is made about the probability or fixed-point argument that produces those inequalities for the cube.

A role assigns nonnegative weight to ordered pairs of labels in its list.
A small label set pays for roles whose entire lists it contains. For large
label sets, the complementary hit mass pays for roles whose lists meet the
complement. For very small complements a single label's support count is enough.
The theorem `PairedHall.exists_injective_of_pair_certificate` composes
these bounds with Hall and gives an injective assignment. Aggregate cut
conditions replace the original proof's more restrictive pointwise
marginal conditions; constructing the pair table is a separate obligation.

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake env lean -DwarningAsError=true /path/to/PairedHall.lean` from
that pinned Mathlib checkout. Four printed audit targets use only
`propext`, `Classical.choice`, and `Quot.sound`.

`python3 replay.py` and `python3 -O replay.py` test an exact uniform-pair
candidate on all 50,625 nonempty 4-by-4 list systems. Hall permits 37,823;
this fixed pair construction certifies 7,299 with zero false positives.
Failure of the fixed construction is not a Hall obstruction.
