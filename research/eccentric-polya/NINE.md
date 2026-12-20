# Ninth positive index

Use the ten independent test functions below. Write Z = X+iY and R = |Z|².
Take 1, X, Re Z², Re Z³, (3−2R) Re Z⁴ as the common even block.
The odd block starts with Y, XY, Im Z³, (3−2R) Im Z⁴ / 2.
Its last direction is YR(2−R) for 5r ≤ 2, and (4−3R) Im Z⁵ for 5r > 2.

Both choices work at equality. No lower bound on clearance enters the
algebraic argument. Reflection in Y makes both mass and energy cross
terms vanish between the two blocks. Distinct angular frequencies
and, at frequency one, independence of the radial factors prove linear
independence on the plane, hence on any nonempty open set by polynomial
identity. The disk moment formula in the overview yields the input
matrices for 420(36 M − (1−r²)E), with integrals divided by π.

EccentricPolya.Nine.switchNine proves positivity for every nonzero
coefficient vector. As in [the previous two indices](INTERMEDIATE.md),
the moment identification and min–max are written steps. Together they
give the strict ninth-index bound on the separated domains. There is
no claim here for the actual spectrum at tangency or for all indices.

Regenerate with SymPy using

    python3 research/eccentric-polya/generate_nine.py /tmp/nine
    for f in /tmp/nine/EccentricPolyaNine*.lean; do diff -u "formalization/lean/$(basename "$f")" "$f"; done
