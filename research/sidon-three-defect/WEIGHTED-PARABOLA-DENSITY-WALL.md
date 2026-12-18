# A density obstruction for weighted-parabola Sidon packing

This complements [the polynomial-diameter packing](PACKED-ODD-CYCLES.md). For this lift, a positive fraction of the finite-field parameters cannot survive Sidon uniqueness. This is construction-specific, not an Erdős #30 bound.

For prime p, with [·] the least residue mod p, put C=4p+1, D=4p(4p+2), and pack a mark of type b at parameter t as bD+[bt]+C[bt²]. Use the original gadget types −13, 4, 9, 100, 104, 113. It is enough to keep types 4 and 9 in view.

Color t∈{0,…,p−1} by the four quarter labels floor(4r/p) of its two residues for each of types 4 and 9. In a monochromatic progression z+ks for k=0,…,18, compare the type-4 and type-9 pairs at offsets (18,5) and (0,13). The modular first and second moments match, because 4·18+9·5=9·13 and 4·18²+9·5²=9·13². Same-quarter matching within each type bounds the difference of corresponding residue sums by less than p, so the modular equalities lift to integer equalities. Injectivity within the type-4 block and separation of the two type blocks make the unordered pairs distinct.

**Lean checked:** `no_mono_progression_of_unique_sums` formalizes the finite obstruction, including the carry and distinctness arguments. `exact_same_color_101` and `exact_collision_101` check a concrete collision. `no_unconditional_lift_23` checks that the integer sums can disagree when the carry condition is dropped. Axiom audits are at the end of the source.

**Written corollary:** If T survives Sidon uniqueness, every one of its at most 256 color classes is progression-free at length 19. Thus |T| ≤ 256 r₁₉(p) = o(p), by [Szemerédi’s theorem](https://doi.org/10.4064/aa-27-1-199-245). Nonempty packings of this form have diameter Θ(p²), from the type offsets, so this lift cannot achieve diameter O(|T|²). The use of Szemerédi’s theorem and the asymptotic corollary are not formalized here. Other quadratic packings remain open.

**Reproduce:** Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In an environment pinned to that pair with dependencies built, run:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/SidonWeightedParabola.lean
```

Local compilation exited 0. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. This is not an independent kernel-replay or registry certificate.

**Next:** Try a genuinely different gadget parametrization; optimizing the residue bins of this fixed lift does not remove the forced collision.
