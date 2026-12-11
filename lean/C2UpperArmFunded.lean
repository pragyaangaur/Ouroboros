import Collatz.Community.Ledger.C2LowerArmForced
import Collatz.Community.Ledger.OriginalWalletGraphUnconditional

/-! # The upper arm of `C_2` is funded

Part `lean-05b15de09d1b` (source note n-d89817fe20 §3). On the cylinder
`C_2 = {B % 4096 = 1370, B % 3^46 = 4420194274843909107949}` with `2^55 ≤ B`, the upper value
`9B-1` meets a paid `y` (from `C2LowerArm.upper_witness`), so in the original-wallet graph the
vertices `9B-1` and `1` are joined. On `S ∩ C_2` the callback is then equivalent to the lower
arm alone: `Callback B ↔ Reach B (vB B) (vOne B)`.
-/

namespace CollatzConjecture.C2UpperArmFunded

open OriginalWalletGraph

/-- (1) The upper value `9B-1` is funded on `C_2`. -/
theorem funded_upper (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) (hB : 2 ^ 55 ≤ B) :
    Funded B (9 * B - 1) := by
  obtain ⟨-, hrun, hpos, hcost, -⟩ := C2LowerArm.upper_witness B h2 h3 hB
  generalize (2 ^ 55 * (9 * B - 1) - 94090392718365094635841) / 3 ^ 48 = y at hrun hpos hcost
  generalize 9 * B - 1 = u at hrun ⊢
  refine ⟨y, hpos, hcost, 0, 55, ?_⟩
  rw [Function.iterate_zero, id_eq]
  exact hrun.symm

/-- The edge between `vOne` and `vU` on `C_2`. -/
theorem edge_one_upper (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) (hB : 2 ^ 55 ≤ B) :
    Edge B (vOne B) (vU B) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, funded_upper B h2 h3 hB⟩))

/-- (2) On `S ∩ C_2`, the callback is the lower arm alone. -/
theorem callback_iff_reach_one (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) (hB : 2 ^ 55 ≤ B)
    (hS : TriplingMersenneSupport.S B) :
    Callback B ↔ Reach B (vB B) (vOne B) := by
  have pB : 0 < B := lt_of_lt_of_le (by positivity) hB
  have e := edge_one_upper B h2 h3 hB
  rw [OriginalWalletGraphUnconditional.callback_iff_reach_unconditional pB hS]
  constructor
  · intro r
    exact Relation.ReflTransGen.tail r (edge_symm e)
  · intro r
    exact Relation.ReflTransGen.tail r e

/-- (3) On `S ∩ C_2`, `Funded B B` gives the callback. -/
theorem callback_of_funded_self (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) (hB : 2 ^ 55 ≤ B)
    (hS : TriplingMersenneSupport.S B) (hf : Funded B B) : Callback B := by
  rw [callback_iff_reach_one B h2 h3 hB hS]
  exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, hf⟩)))

end CollatzConjecture.C2UpperArmFunded

#print axioms CollatzConjecture.C2UpperArmFunded.callback_iff_reach_one
#print axioms CollatzConjecture.C2UpperArmFunded.callback_of_funded_self
