# Lean certificate interfaces for Erdős #373

These files formalize the arithmetic interfaces of the computer-assisted argument, not the full bounded classification. They make no abc assumption and do not use floating point.

| Declaration | What Lean checks |
|---|---|
| `Hickerson373.cancel_top_factorial` | Cancelling the largest factorial turns the remaining product into the exact descending block. |
| `Hickerson373.block_max_slot` | At a maximal valuation slot, the sum of valuations at the other slots is at most the valuation of `(d-1)!`. |
| `Hickerson373.block_forces_prime_power_slot` | A lower bound on the block valuation gives a prime-power divisibility constraint on one slot. |
| `Hickerson373.residual_factorial_budget` | For an actual factorial identity with `n < 2^(k+1)`, the remaining factors have total 2-adic budget at most `k + v₂((n-a-1)!)`. |
| `Hickerson373.factorial_argument_cap` | Every factorial argument with 2-adic cost at most `b` is at most `2*b+1`. |
| `Hickerson373.factorial_product_le_of_certificate` | Finite array base and transition inequalities imply an upper bound for arbitrary residual factorial lists, including repeated factors. |
| `Hickerson373.four_hickerson_products` | All four positive witnesses are exact kernel computations. |

Replay from a Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` project using `lake env lean -DwarningAsError=true PATH_TO_FILE` on each Lean file. The declarations print their transitive axioms. No `native_decide`, `sorry`, or custom axioms.

**Open certification gates:** instantiate and kernel-check a concrete finite array (or an equivalent smaller rational/integer inequality certificate); certify the CRT residue coverage and residual prime witnesses; and account for the imported analytic and smooth-pair results, or replace them with internally proved inputs. The four equalities are not a formal completeness proof. `PROOF.md` and `verify.py` retain the scope of the existing written and computer-assisted claim.
