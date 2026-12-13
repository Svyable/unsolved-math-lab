# BridgeScore — math into music, a language to formulate in

Sven, Dec 12: turn the math into music, create a new language to formulate in.
Geometry first: a proof is a shape; a score is that shape with time added.

## Dictionary

| Math | Music | Why exact |
|---|---|---|
| location / anchor | pitch | absolute, must be re-earned |
| difference / lag | interval | location-free geometry |
| budget | duration | how long a charge may ring |
| charge | velocity | how hard it hits |
| excess (charge−price·budget)₊ | dissonance | unpaid mass, audible |
| bridge lemma | modulation | same shape, new key, hypotheses cross explicitly |
| clone | canon | plan inherited, status (key) not |
| reflection | inversion | involution, proved |
| backwards induction | retrograde | read the proof from the cadence |
| strict paid descent | cadence | equality unpaid; cycles impossible |
| Hofstadter reflect/reconstruct | fugue | subject generates its own answers |
| pyramid | overtone stack | base wide, apex one pitch |
| falsifier | wrong note | smallest witness that breaks the line |

## Language

```
voice owner: 60/1@10 67/10@1 72/4@3     # pitch/dur@vel
transpose +7   invert 60   retro   canon +12
```

Semantics in `bridge_score.py` (parse, transforms, render to timed
frequency events); finite core in `BridgeScore.lean` (core-only):
transpose preserves intervals, inversion/retrograde involutions,
canon length + plan preservation, charge ≤ budget + excess spine,
location-pairing falsifier (excess 9 vs 0, same multisets),
cadence strictness. Checker `check_bridge_score.py`: 2,000 random
scores, falsifier and boundary (unison/octave/A440) controls,
passes `python3` and `python3 -O`.

## Formulation examples

- **460:** owner = voice, budget 1/a = duration, H_a = velocity;
  delayed acquisition = dissonance that will not resolve.
- **Sidon:** lags = intervals; anchored windows = where the chord
  actually sits — homometric sets sound identical as intervals,
  different as anchored chords (3≠2).
- **Collatz:** rank = pitch, paid edge = cadence step down;
  separating cut = a phrase that cannot cadence.

Labels: written language + PURE Lean finite spine + computational
checker. No theorem about 460/Sidon/Collatz is claimed; the language
is a formulation surface, status re-earned per front.
