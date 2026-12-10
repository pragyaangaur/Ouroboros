import Collatz.Community.Ledger.CarrierMinimumDivisibility
import Collatz.Community.Ledger.CarrierDefectSign

/-! # carrier_pos / carrier_min without a sign premise on the defect

With at least two full copies of a contracting word `v` (letters ≥ 1), the defect of the start
`y` is never negative (CarrierDefectSign.root_le_of_twice). So the strict premise
`0 < defect v y` of carrier_pos / carrier_min reduces to `defect v y ≠ 0`, i.e. `y` is not the
exact cycle root of `v`. -/

namespace CollatzConjecture.CarrierNoRoot
open CollatzConjecture CarrierMinimumDivisibility

theorem affineWord_split : ∀ {u w : List ℕ} {x z : ℕ}, AffineWord (u ++ w) x z →
    ∃ y, AffineWord u x y ∧ AffineWord w y z := by
  intro u
  induction u with
  | nil => intro w x z h; exact ⟨x, AffineWord.nil x, by simpa using h⟩
  | cons a u ih =>
    intro w x z h
    cases h with
    | cons hstep hrest =>
      obtain ⟨y, h1, h2⟩ := ih hrest
      exact ⟨y, AffineWord.cons hstep h1, h2⟩

/-- Two copies of `v` force a nonnegative defect at the start. -/
theorem defect_nonneg {v : List ℕ} {k : ℕ} {t : List ℕ} {y x : ℕ} (hk : 2 ≤ k)
    (hletters : ∀ a ∈ v, 1 ≤ a) (hcontract : 3 ^ v.length < 2 ^ v.sum)
    (h1 : AffineWord (repWord v k ++ t) y x) : 0 ≤ defect v (y : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : repWord v (j + 2) ++ t = (v ++ v) ++ (repWord v j ++ t) := by
    simp [repWord, List.append_assoc]
  rw [e] at h1
  obtain ⟨z, h2, -⟩ := affineWord_split h1
  have := CarrierDefectSign.root_le_of_twice hletters hcontract h2
  rw [defect_eq]
  show 0 ≤ ((2 : ℤ) ^ v.sum - 3 ^ v.length) * (y : ℤ) - (wordNumerator v : ℤ)
  linarith

theorem carrier_pos_of_ne {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hletters : ∀ a ∈ v, 1 ≤ a) (hcontract : 3 ^ v.length < 2 ^ v.sum)
    (hne : defect v (y : ℤ) ≠ 0)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    0 < defect (v.drop φ ++ v.take φ) (x : ℤ) :=
  carrier_pos hφ (lt_of_le_of_ne (defect_nonneg hk hletters hcontract h1) hne.symm) h1 h2

theorem carrier_min_of_ne {v : List ℕ} {k φ : ℕ} {y x u : ℕ} (hk : 2 ≤ k) (hφ : φ < v.length)
    (hletters : ∀ a ∈ v, 1 ≤ a) (hcontract : 3 ^ v.length < 2 ^ v.sum)
    (hy : 0 < y) (hne : defect v (y : ℤ) ≠ 0)
    (h1 : AffineWord (repWord v k ++ v.take φ) y x) (h2 : AffineWord (v.drop φ) x u) :
    ((3 : ℤ) ^ v.length) ^ k * 2 ^ v.length < (2 : ℤ) ^ v.sum * (x : ℤ) :=
  carrier_min (by omega) hφ hletters (by exact_mod_cast hcontract) hy
    (lt_of_le_of_ne (defect_nonneg hk hletters hcontract h1) hne.symm) h1 h2

#print axioms carrier_pos_of_ne
#print axioms carrier_min_of_ne
end CollatzConjecture.CarrierNoRoot
