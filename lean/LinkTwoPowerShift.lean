import Collatz.Community.Ledger.LinkHelperClasses

/-!
# The 2-power shift of the link rule

`G P v` is `P(4v−1) → P(8v−1)`. Both `4(2u)−1` and `8(2u)−1` are odd, and one shortcut step
sends them to `4(3u)−1` and `8(3u)−1`. So `G(2u) ↔ G(3u)`, and by iteration
`G(2^k u) ↔ G(3^k u)`. The right side is larger than the left, so classes of high 2-adic
valuation cannot be closed by helpers below `v`. This explains why the word certificates
cover only about 2% of `v ≡ 0 mod 32`.
-/

namespace CollatzConjecture.LinkTwoPowerShift

open LinkHelperClasses (G)

/-- One shortcut step on both sides of the link rule: `G(2u) ↔ G(3u)`. -/
theorem G_two_mul_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ} (hu : 1 ≤ u) :
    G P (2*u) ↔ G P (3*u) := by
  have h1 : shortcutStep (4*(2*u)-1) = 4*(3*u)-1 := by
    have : ¬ Even (4*(2*u)-1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨4*u-1, by omega⟩
    show (if Even (4*(2*u)-1) then (4*(2*u)-1) / 2 else (3*(4*(2*u)-1)+1)/2) = _
    rw [if_neg this]; omega
  have h2 : shortcutStep (8*(2*u)-1) = 8*(3*u)-1 := by
    have : ¬ Even (8*(2*u)-1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨8*u-1, by omega⟩
    show (if Even (8*(2*u)-1) then (8*(2*u)-1) / 2 else (3*(8*(2*u)-1)+1)/2) = _
    rw [if_neg this]; omega
  unfold G
  rw [hp (4*(2*u)-1), hp (8*(2*u)-1), h1, h2]

/-- Iterated: `G(2^k u) ↔ G(3^k u)`. -/
theorem G_pow_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ} (hu : 1 ≤ u) :
    ∀ k, G P (2^k*u) ↔ G P (3^k*u) := by
  intro k
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have e1 : 2^(k+1)*u = 2^k*(2*u) := by ring
    rw [e1, ih (u := 2*u) (by omega)]
    have h3 : 1 ≤ 3^k*u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e3 : 3^k*(2*u) = 2*(3^k*u) := by ring
    rw [e3, G_two_mul_iff hp h3]
    have e4 : 3*(3^k*u) = 3^(k+1)*u := by ring
    rw [e4]

end CollatzConjecture.LinkTwoPowerShift

#print axioms CollatzConjecture.LinkTwoPowerShift.G_pow_iff
