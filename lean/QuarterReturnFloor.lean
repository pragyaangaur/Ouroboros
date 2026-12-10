import Mathlib

/-! # Price exclusions for the quarter-return cut (n-37e5646335)

`W = 1769481`, `32 B = 3^h q + 5`, `N = 2^(h-2) q`, quarter centre `M = f N` with `512 ∣ M`,
largest purchase `c = 81 M / 8 - 8`. For `f = 4` (`M = 2^h q`) and `h ≤ 49`, and for `f = 8`
(`M = 2^(h+1) q`) and `h ≤ 51`, the purchase is not affordable at the original parent:
`B ≤ W * c`. -/

namespace CollatzConjecture.QuarterReturnFloor

private theorem key4 : ∀ h, h ≤ 49 → 2 * 3 ^ h + 10 ≤ 647 * 1769481 * 2 ^ h := by
  intro h hh; interval_cases h <;> norm_num

private theorem key8 : ∀ h, h ≤ 51 → 2 * 3 ^ h + 10 ≤ 647 * 1769481 * 2 ^ (h + 1) := by
  intro h hh; interval_cases h <;> norm_num

private theorem core {B q X Y M : ℕ} (shape : 32 * B = Y * q + 5) (hq : 0 < q) (hM : M = X * q)
    (h512 : 512 ∣ M) (key : 2 * Y + 10 ≤ 647 * 1769481 * X) :
    B ≤ 1769481 * (81 * M / 8 - 8) := by
  obtain ⟨m, rfl⟩ := h512
  have hm : 0 < m ∨ m = 0 := by omega
  rcases hm with hm | rfl
  · have e : 81 * (512 * m) / 8 = 5184 * m := by omega
    rw [e]
    have hq1 := Nat.mul_le_mul_right q key
    have h10 : 10 ≤ 10 * q := by omega
    -- 2*(32B) ≤ 647*W*M  and  64*(5184m - 8) ≥ 647*512m
    have : 2 * (32 * B) ≤ 647 * 1769481 * (512 * m) := by
      rw [shape, hM]; nlinarith
    omega
  · simp at hM
    rcases hM with h | h
    · subst h; omega
    · omega

theorem not_affordable_four {B q h : ℕ} (shape : 32 * B = 3 ^ h * q + 5) (hq : 0 < q) (hh : h ≤ 49)
    (h512 : 512 ∣ 2 ^ h * q) : B ≤ 1769481 * (81 * (2 ^ h * q) / 8 - 8) :=
  core shape hq rfl h512 (key4 h hh)

theorem not_affordable_eight {B q h : ℕ} (shape : 32 * B = 3 ^ h * q + 5) (hq : 0 < q)
    (hh : h ≤ 51) (h512 : 512 ∣ 2 ^ (h + 1) * q) :
    B ≤ 1769481 * (81 * (2 ^ (h + 1) * q) / 8 - 8) :=
  core shape hq rfl h512 (key8 h hh)

#print axioms not_affordable_four
#print axioms not_affordable_eight
end CollatzConjecture.QuarterReturnFloor
