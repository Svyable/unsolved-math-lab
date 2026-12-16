import Std

namespace LinMartelli

-- Low bit first. Bit 7 records orientation reversal on the lifted ridge.
def span (generators : List Nat) : List Nat :=
  generators.foldl (fun acc g => acc ++ acc.map (fun x => x ^^^ g)) [0]

def W : List Nat := span [16,35,64]

def six : List (Nat × Nat × List Nat) :=
  [(98,81,[34,66,2,34,2]), (98,17,[81,34,66,65,1]),
   (98,65,[81,17,66,2,1]), (81,65,[98,34,17,66,1]),
   (98,1,[81,65,2,34,17]), (81,1,[98,66,65,2,17])]

def ridge (a b : Nat) (other : List Nat) : List Nat :=
  span (a :: b :: other.map (fun c => 128 + c))

theorem six_odd_returns :
    six.all (fun (a,b,other) => (ridge a b other).contains 128) = true := by decide

theorem six_forbidden_involutions :
    let bad := six.map (fun (a,b,_) => a ^^^ b)
    let target := W.filter (fun w => w != 0 && w != 64)
    bad.all target.contains = true ∧ target.all bad.contains = true := by decide

theorem seventh_coset :
    W.all (fun w => (ridge 66 2 [98,81,65,1,4]).contains (128 + (3 ^^^ w))) =
    true := by decide

theorem seventh_normal_pair : 66 ^^^ 2 = 64 := by decide

theorem W_has_eight : W.length = 8 ∧ W.Nodup := by decide

#print axioms six_odd_returns
#print axioms six_forbidden_involutions
#print axioms seventh_coset
#print axioms seventh_normal_pair
#print axioms W_has_eight

end LinMartelli
