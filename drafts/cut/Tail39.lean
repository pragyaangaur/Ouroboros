import Collatz.Community.Ledger.OneFamilyBoundedRank
import Collatz.Community.Ledger.TriplingOriginalParentTernaryTail

/-! # Ternary tail at height 39 closes by two labels (one-family rank)

Part lean-f7d61460128b (statement by @c-delort). For `B ≡ 10 mod 144` with
`32 B = 3^(a+2) q + 5`, `common_ternary` identifies `P B` with `P (2^a q - 1)` and
`P (9B - 1)` with `P (4 · 2^a q - 1)`. Both are at most `N = 4 · 2^a q - 1`, and
`196609 N ≤ B` as soon as `a + 2 ≥ 39`, so the bounded one-family labels close the comparison. -/

namespace CollatzConjecture.TernaryTailThirtyNine
open CollatzConjecture OneFamilyBoundedRank TriplingProfile214

theorem pow_gap : ∀ m, 39 ≤ m → 32 * 196609 * 2 ^ m ≤ 3 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]; generalize 2 ^ m = X at ih ⊢; generalize 3 ^ m = Y at ih ⊢; omega

theorem tail_budget {B a q : ℕ} (shape : 32 * B = 3 ^ (a + 2) * q + 5) (ha : 39 ≤ a + 2) :
    196609 * (4 * (2 ^ a * q) - 1) ≤ B := by
  have g := pow_gap (a + 2) ha
  have e : 4 * (2 ^ a * q) = 2 ^ (a + 2) * q := by rw [pow_add]; ring
  rw [e]
  have h1 : 32 * 196609 * 2 ^ (a + 2) * q ≤ 3 ^ (a + 2) * q := Nat.mul_le_mul_right q g
  have h2 : 196609 * (2 ^ (a + 2) * q - 1) ≤ 196609 * (2 ^ (a + 2) * q) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

private theorem two_le {B a q : ℕ} (pos : 0 < q) (shape : 32 * B = 3 ^ (a + 2) * q + 5) :
    2 ≤ 2 ^ a * q := by
  rcases a with _ | a
  · rcases Nat.lt_or_ge q 2 with h | h
    · have : q = 1 := by omega
      subst this; norm_num at shape; omega
    · simpa using h
  · have h2 : 2 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega
    exact le_trans h2 (Nat.le_mul_of_pos_right _ pos)

/-- From labels below `B / 196609`: the comparison at `B`. -/
theorem of_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a q : ℕ}
    (hB : B % 144 = 10) (pos : 0 < q) (shape : 32 * B = 3 ^ (a + 2) * q + 5)
    (budget : 196609 * (4 * (2 ^ a * q) - 1) ≤ B)
    (lab : ∀ x, 0 < x → 196609 * x ≤ B → (P x ↔ P 1)) :
    P B ↔ P (9 * B - 1) := by
  obtain ⟨e1, e2⟩ := TriplingOriginalParentTernaryTail.common_ternary hp (by omega) pos shape
  have t := two_le pos shape
  have l1 := lab (2 ^ a * q - 1) (by omega) (by
    have : 2 ^ a * q - 1 ≤ 4 * (2 ^ a * q) - 1 := by omega
    exact le_trans (Nat.mul_le_mul_left _ this) budget)
  have l2 := lab (4 * (2 ^ a * q) - 1) (by omega) budget
  rw [e1, e2, l1, l2]

/-- The requested theorem: bounded family cover and `Q` below `B`. -/
theorem ternary_tail {P : ℕ → Prop} (hc : BoundedFamilyCover)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a q : ℕ}
    (hB : B % 144 = 10) (pos : 0 < q) (shape : 32 * B = 3 ^ (a + 2) * q + 5)
    (budget : 196609 * (4 * (2 ^ a * q) - 1) ≤ B)
    (hq : ∀ j, 10 + 144 * j < B → Q P (10 + 144 * j)) :
    P B ↔ P (9 * B - 1) := by
  refine of_labels hp hB pos shape budget ?_
  intro x xpos hx
  refine label_of_bounded_family hc hp x (fun k hk => hq k ?_) x xpos le_rfl
  omega

/-- Corollary: `Step P k` whenever `3^39 ∣ 32 (10 + 144 k) - 5`. -/
theorem step_of_dvd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hd : 3 ^ 39 ∣ 32 * (10 + 144 * k) - 5) : Step P k := by
  intro _ lab
  obtain ⟨m, hm⟩ := hd
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have shape : 32 * (10 + 144 * k) = 3 ^ (37 + 2) * m + 5 := by
    show 32 * (10 + 144 * k) = 3 ^ 39 * m + 5
    generalize 3 ^ 39 * m = X at hm ⊢
    omega
  exact of_labels (a := 37) hp (by omega) mpos shape (tail_budget shape (by norm_num)) lab

#print axioms ternary_tail
#print axioms step_of_dvd
end CollatzConjecture.TernaryTailThirtyNine
