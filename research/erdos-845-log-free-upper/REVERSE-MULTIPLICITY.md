# Actual reverse multiplicities, with no postulated density laws

Candidate module stacked on the finite-support averaged history proof. For a finite odd multiplier schedule with mesh floor D, define c_0(i)=1_{i=0} and c_{t+1}(i)=sum of c_t over the m_t-cell block numbered floor(i/2). This is exactly the reverse threshold group-and-split multiplicity recurrence in zero-based indexing; one old path produces one path in each of two adjacent output cells. The support is at most 2^t.

The remaining multiplier product s_t clears all denominators: f_t=D*s_t*c_t, Q=w_0*s_0, E_t=w_t*D*s_t^2*sum c_t^2. The module constructs an AveragedHistory with these explicit definitions. It proves the actual common-scale average, finite support, and exact energy identity. At the end s_L=1 and w_0*s_0=2^L w_L. The certified-history theorem is invoked to obtain the target small-ball estimate

 (L+1) (D * sum_{i<n} c_L(i))^2 <= 3456 (n*2^L*w_L)^2.

When w_L<=pD this gives probability <=59 p n/sqrt(L+1). No local grid laws are postulated as premises. The remaining exact Lean interface is the equality of c_t to the enumeration of threshold bitwords (then use the already-certified pathwise dual #181, and actual arithmetic window and octave counting transport). Exact-head audit pending; no full upper-count or priority claim.