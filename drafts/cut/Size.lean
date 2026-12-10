import Mathlib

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

#print axioms tail_budget
