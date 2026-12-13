# Trifference insertion certificates

Trifference on ternary words means that each triple of distinct words has a coordinate whose three symbols are distinct. This standalone Lean module proves that adding one outside word after deleting a subset is legal exactly when the deleted vertices hit every incumbent pair that fails to form such a coordinate with the newcomer. It also verifies a 31-word length-ten plateau witness. Starting from [Mergen's publicly documented incumbent](https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html#attempts), the recorded swap removes 25650 and 42471 and inserts 24976 and 43148 (least-significant ternary digit is coordinate zero). This is not an upper bound or a new lower bound on T(10).

Reproduce with Lean 4.33.1, no Mathlib required:

    lean -DwarningAsError=true TrifferenceInsert.lean

The certificate uses kernel evaluation (not native_decide). The file prints transitive axioms for both headline theorems.
