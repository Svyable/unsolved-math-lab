# High-stride exceptional-overlap matching

Parent #151 at 4ec9f12082b2a66ccd91c198be8f6ef7398510a0; uses actual MinimalDual.marks and Circuit. Written proof + independent replay; new Lean source awaits its own kernel receipt.

Define High N a iff 2N<3a and a<=N. Define DoubleOverlap k N a b iff a!=b and two distinct marks in the actual strict interval (k,k+3N) are multiples of both. For a<b, their positive gap d is <3N and d=a*i=b*j. Both i,j in {1,2,3,4}. Upper-band inequalities eliminate all choices except (4,3). Therefore d=4a=3b. The two marks satisfy 3x<3k+N and 3y>3k+8N. No three common marks exist. If one high stride has two neighbors, either their 4:3 ratios have the same direction (same neighbor) or the two opposite ratios force a high-band pair spanning factor 16/9, impossible in a band of ratio <3/2. Thus the exception graph is a matching. For any central mark of an actual minimal Hall circuit consisting of high strides, parent two_supports gives distinct supporters; they can share only that mark. This directly adds same-mark constraints to the finite circuit search; it does not assert that the entire 13-stride circuit lies in the high band.

## Hypothesis ledger
- Strict open integer marks, actual divisibility: inherited as definitions, rebuilt parent.
- All-high band: explicit extra hypothesis; not proved for surviving #650 profiles.
- Gap <3N and positive, strict high inequalities: essential for ratio table.
- Circuit two_supports: exact parent theorem, imported and rebuilt.
- Real floor transport, other bands, empty cuts, all thirteen closure: not crossed.
- No duplicate clearance beyond inspected own repo searches; no priority claim.

## Replays
Independent JS {"windows":11040,"pairs":1093260,"exceptional":526,"central":48254}. Genuine 4:3 edge at N=13,k=35,a=9,b=12, shared 36,72. Boundary a=8,b=12,N=12,k=23 gives a different ratio with 24,48. Broader half band N=11,k=23,a=6 has neighbors 8 and 9. Empty/unit and central strip controls. 11 named audit targets, exact-head workflow. No local Lean binary in this session. No upstream, Palomar or merge.
