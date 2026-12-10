# The complementary-class pairing transports short defects into the bulk

## Exact finite statement

Read a linear Sidon set in [0,v−1], v odd. A doubled complementary class is a class {d,v−d} whose two lengths both occur as positive differences. The class determines two unique pairs. There are two types:

* The pairs share a mark. This is a three-mark cyclic arithmetic progression with the same shared extremal mark.
* The pairs use four marks, l<a<b<r. The disjoint noncrossing pairing cannot sum to v since its sum is at most r−l<v. The two other pairings have the same sum, namely (r−l)+(b−a)=(b−l)+(r−a). Thus exactly two distinct complementary classes come from this quadruple.

Each of the two classes recovers the quadruple, by uniqueness of the positive difference representations. Swapping the two pairs is a fixed-point-free involution on four-mark doubled classes. Hence if P is the total doubled-class count, T the three-mark doubled classes and Q the sorted four-sets with (r−l)+(b−a)=v, then P=T+2Q.

## Local-to-bulk injection

For a nested pair with b−a short, the second class is strictly larger when represented by its shorter length: both b−l and r−a exceed b−a. In particular if the inner pair sits at least h away from both exterior marks, both crossing lengths are ≥h. The map from such short classes to their bulk companions is injective. Thus any d<h doubled class with a four-mark nested realization and the stated isolation contributes a distinct doubled class at or above h. This rules out keeping all such defects at short scales. It does not control the three-mark exceptions or force a contradiction at #30 saturation.

## Evidence and next gate

The local identity, class distinction, and injectivity of the sorted quadruple from its bulk class are proved in `DefectTransport.lean`. Replayed with Lean 4.35.0-rc2 and warnings-as-errors: propext, Classical.choice and Quot.sound only, no admissions. The finite inventory P=T+2Q is the written assembly and was independently replayed across all 10,262 nonempty linear Sidon sets on odd circles up to v=19: 9,744 doubled classes, 6,468 three-mark classes, 1,638 four-sets. Run `node research/sidon-three-defect/defect-transport.mjs`.

Next proof gate: show quantitatively that the short classes forced by endpoint concentration predominantly have isolated inner pairs. Then charge the injected bulk partners against a real structural bound, not the global Z−P balance alone. Keep the open HZ full-curve work separate; this result does not certify a better Sidon coefficient.
