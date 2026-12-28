# Physical Sturm and Neumann estimates for §2

These results concern one space dimension. They do not assert the planar
inequality, spectral separation on a rectangle or conformal gluing.

## Strict index

In the namespace EccentricPolya.Shoot, Sobolev uses a continuous real
representative u and its integrable derivative v, with v² integrable and
u(x) = u(a) + ∫ₐˣ v throughout the closed interval. This is the elementary
one-dimensional H¹ description. The quadratic form is ∫(v² − q u²).
Negative D q a b n requires an n-column synthesis for which every
nonzero real coefficient vector gives strictly negative energy. D=true
requires zero traces. D=false imposes neither trace. The index is the
supremum over n in the extended naturals.

* **finiteIndex** proves finiteness by a mesh of N trace constraints,
  with N > sup|q| (b−a)² + 1 sufficient. A pinned cell of length h
  costs at most h² sup|q| times its kinetic energy in potential energy.
* **trialSpace** constructs the physical Dirichlet trials for each
  nπ < ∫√(A+Bt). Lean's real square root vanishes for negative arguments.
  **affineIndex** gives the bound ceil(action/π)−1 with natural subtraction.
  **physicalC₀** gives action/π−1 ≤ index with no count or ODE premise.
  Both endpoint choices are covered. Equality in the action threshold
  excludes the last sine. In particular the constant-potential formula
  is consistent with this strict convention.

For a turning point, trim retains a closed interval in q>0 with the strict
action margin. Decreasing slopes use reflection. For positive slope B the
clock τ=2p³/(3B), p=√q, has derivative p. The zero-energy physical
angle is obtained by composition with the action-time solution from
Picard–Lindelöf. **actionBound** invokes Phase.noLoss. A constant slope-zero
potential uses the action integral directly. Continuous shooting gives
distinct negative energies at the required interior phase levels.

Wave records u'=v and v'=−(q+E)u with actual derivatives in the original
coordinate. Modes.green integrates the derivative of vᵢuⱼ to diagonalize
the form. Modes.negative excludes cancellation for every nonzero vector.
sobolev_extend checks the integral identity across both artificial cuts
after zero extension. There is no zero-count or oscillation input.

## Neumann law

For a<b and q positive affine on [a,b], **neumannLaw** constructs θ
with θ(a)=π/2 and θ'=√q+q' sin(2θ)/(4q). The strict classical Neumann
spectrum of −u''−qu below zero is finite, of cardinality

    ceil((θ(b)−π/2)/π).

The theorem uses natural ceiling. negativeN requires a nonzero classical
solution with both derivative traces zero. simpleN proves every solution
with left Neumann data is a scalar multiple of the normalized one on the
interval. Thus counting distinct energies counts multiplicity here.
The spectral parameter enters the scaled angle velocity as E sin²(θ)/p.
Gronwall gives continuous dependence. An exponential barrier orders the
shots. If two energies meet at a terminal Neumann level, the derivative
of their difference contradicts its one-sided boundary sign. The level
at E=0 is therefore excluded exactly. This proof does not require
differentiating the angle with respect to energy.

**physicalNeumannLaw** identifies this count with the full free H¹
negative index. The lower bound spectralTrials uses the classical modes.
For the upper bound, picone regularizes the logarithmic derivative of a
nonnegative solution y to y′/(y+δ). Compactness and vanishing traces of
the trial function u at zeros of y give a uniform upper bound tending to
zero for δ q u²/(y+δ). This controls the error after completing the square.
oneCell allows a free right endpoint when y′ there is nonnegative.

**nodalPins** cuts at angle π, restarts at angle zero and repeats. If
the final angle is at most kπ+π/2, k trace constraints suffice to make
the entire form nonnegative. A larger negative family has a nonzero
coefficient vector in the kernel of the trace map, a contradiction.
This proves freeCrossing without assuming completeness of the classical
eigenfunctions. The positive-potential hypothesis belongs to this scaled
angle formula. The lower bound physicalC₀ allows turning points.

## Sharpness and the integrated consequence

**threshold** proves the Dirichlet index is zero on [0,1] for q=π².
For 0<k<π, complete the square using the logarithmic derivative of
cos(k(t−1/2)). The absolutely continuous fundamental theorem removes the
boundary term. Continuity of the scalar quadratic in k proves the
inequality at π without dividing by an endpoint zero. **sharp** then
forces C≥1 in any universal Dirichlet lower bound. **firstNeumann**
checks exactly one strict negative energy for the same potential.
**firstFree** checks the same value for the H¹ index.
The constant survives and the first cosine is excluded.

**physicalQuarter** combines both one-dimensional results. On [0,1]
take A(t)=a+et in 1±1/4096 and X≥1024. Put qᵥ=X²(A−v²) and let F(v)
be the physical free form index for qᵥ. Then

    ∫₀^(65/64) [ F(v) − (X/π) ∫₀¹ √((A(t)−v²)₊) dt ] dv ≥ 1/4.

The central part uses the actual normalized Neumann angle via
spectralTrials. The two edges use physicalC₀. Monotonicity in the
potential gives integrability. This theorem needs neither a phase
witness nor an error bound as input. The endpoint 65/64 exceeds the
largest possible square root of A.

## Replay

The held branch uses the pinned mathlib checkout from #217. The push
workflow runs replay-six.sh with leanchecker and audits all listed
declarations. No Miller comparison tables are generated by this job.
