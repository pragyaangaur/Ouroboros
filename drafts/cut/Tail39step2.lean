import Collatz.Community.Ledger.TernaryTailThirtyNine

/-! # `Step P k` at every parent with `3^39 ∣ 32 (10 + 144 k) - 5` -/

namespace CollatzConjecture.TernaryTailThirtyNineStep
open CollatzConjecture OneFamilyBoundedRank TernaryTailThirtyNine

/-- Corollary: `Step P k` whenever `3^39 ∣ 32 (10 + 144 k) - 5`. -/
theorem step_of_dvd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hd : 3 ^ 39 ∣ 32 * (10 + 144 * k) - 5) : Step P k := by
  intro _ lab
  obtain ⟨m, hm⟩ := hd
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have e39 : (3 : ℕ) ^ (37 + 2) = 3 ^ 39 := congrArg (fun j => (3 : ℕ) ^ j) rfl
  have shape : 32 * (10 + 144 * k) = 3 ^ (37 + 2) * m + 5 := by
    rw [e39]
    generalize 3 ^ 39 * m = X at hm ⊢
    omega
  exact of_labels (a := 37) hp (by omega) mpos shape (tail_budget shape (by norm_num)) lab

#print axioms step_of_dvd
end CollatzConjecture.TernaryTailThirtyNineStep
