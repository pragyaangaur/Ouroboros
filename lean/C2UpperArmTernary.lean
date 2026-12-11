import Collatz.Community.Ledger.C2UpperArmFunded

/-! # The upper arm is funded on the whole ternary class of `C_2`

Extension of `C2UpperArmFunded` (part `lean-05b15de09d1b`, optional item). The witness of
`C2LowerArm.upper_witness` uses neither `B % 4096 = 1370` nor `2^55 ≤ B`: for every
`B ≡ 4420194274843909107949 (mod 3^46)` the start `y = 17968565295475839 + 2^55 * (B / 3^46)`
runs in 55 shortcut steps to `9B-1` and `196609 * y ≤ B`. So `9B-1` is funded on the whole
ternary class, and on `S` intersected with that class the callback is the lower arm alone.
This removes the upper arm on a class `4096` times denser than `C_2`.
-/

namespace CollatzConjecture.C2UpperArmTernary

open OriginalWalletGraph

/-- `9B-1` is funded for every `B` in the ternary class, with no 2-adic or size condition. -/
theorem funded_upper (B : ℕ) (h3 : B % 3 ^ 46 = 4420194274843909107949) :
    Funded B (9 * B - 1) := by
  have hq := Nat.div_add_mod B (3 ^ 46)
  rw [h3] at hq
  generalize B / 3 ^ 46 = q at hq
  subst hq
  have p46 : (3 : ℕ) ^ 46 = 8862938119652501095929 := by norm_num
  have p48 : (3 : ℕ) ^ 48 = 79766443076872509863361 := by norm_num
  have p55 : (2 : ℕ) ^ 55 = 36028797018963968 := by norm_num
  have e9 : 9 * (3 ^ 46 * q + 4420194274843909107949) - 1 =
      79766443076872509863361 * q + 39781748473595181971540 := by
    have : 9 * (3 ^ 46 * q + 4420194274843909107949) =
        (79766443076872509863361 * q + 39781748473595181971540) + 1 := by
      rw [p46]; ring
    rw [this, Nat.add_sub_cancel]
  have orbit : shortcutStep^[55] (17968565295475839 + 2 ^ 55 * q) =
      9 * (3 ^ 46 * q + 4420194274843909107949) - 1 := by
    rw [C2LowerArm.affine, C2LowerArm.base_run.1, C2LowerArm.base_run.2, e9, p48]
    ring
  have pos : 0 < 17968565295475839 + 2 ^ 55 * q := Nat.add_pos_left (by norm_num) _
  have price : 196609 * (17968565295475839 + 2 ^ 55 * q) ≤
      3 ^ 46 * q + 4420194274843909107949 := by
    rw [p46, p55]
    have h1 : 196609 * 17968565295475839 ≤ 4420194274843909107949 := by norm_num
    have h2 : 196609 * 36028797018963968 * q ≤ 8862938119652501095929 * q :=
      Nat.mul_le_mul_right q (by norm_num)
    calc 196609 * (17968565295475839 + 36028797018963968 * q)
        = 196609 * 17968565295475839 + 196609 * 36028797018963968 * q := by ring
      _ ≤ 4420194274843909107949 + 8862938119652501095929 * q := Nat.add_le_add h1 h2
      _ = 8862938119652501095929 * q + 4420194274843909107949 := by ring
  generalize 9 * (3 ^ 46 * q + 4420194274843909107949) - 1 = u at orbit ⊢
  generalize 17968565295475839 + 2 ^ 55 * q = y at orbit pos price
  refine ⟨y, pos, price, 0, 55, ?_⟩
  rw [Function.iterate_zero, id_eq]
  exact orbit.symm

/-- On `S` and the ternary class, the callback is the lower arm alone. -/
theorem callback_iff_reach_one (B : ℕ) (h3 : B % 3 ^ 46 = 4420194274843909107949)
    (hS : TriplingMersenneSupport.S B) :
    Callback B ↔ Reach B (vB B) (vOne B) := by
  have pB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; norm_num at h3
    · exact h
  have e : Edge B (vOne B) (vU B) := Or.inr (Or.inr (Or.inl ⟨rfl, funded_upper B h3⟩))
  rw [OriginalWalletGraphUnconditional.callback_iff_reach_unconditional pB hS]
  constructor
  · intro r
    exact Relation.ReflTransGen.tail r (edge_symm e)
  · intro r
    exact Relation.ReflTransGen.tail r e

/-- On `S` and the ternary class, `Funded B B` gives the callback. -/
theorem callback_of_funded_self (B : ℕ) (h3 : B % 3 ^ 46 = 4420194274843909107949)
    (hS : TriplingMersenneSupport.S B) (hf : Funded B B) : Callback B := by
  rw [callback_iff_reach_one B h3 hS]
  exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, hf⟩)))

end CollatzConjecture.C2UpperArmTernary

#print axioms CollatzConjecture.C2UpperArmTernary.callback_iff_reach_one
#print axioms CollatzConjecture.C2UpperArmTernary.callback_of_funded_self
