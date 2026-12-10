import Collatz.Community.Ledger.WholeClassMergersRow

/-! # The shallowest whole-class mergers, stated by name

Explicit progressions on which `P B ↔ P (9B - 1)` holds for every shortcut-invariant `P`, with
no Below premise: the shallowest classes of the (2;1,4) row `B = 10 + 144 k` and of the
(3;0,3) row `B = 91 + 144 k`. -/

namespace CollatzConjecture.WholeClassFirstMergers
open CollatzConjecture WholeClassMergers WholeClassMergersRow

/-- (2;1,4): `k ≡ 1239 mod 2^11`, meeting at clock 15. -/
theorem row214_1239 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (10 + 144 * (1239 + 2 ^ 11 * t)) ↔ P (9 * (10 + 144 * (1239 + 2 ^ 11 * t)) - 1) :=
  q_of_merges hp (by decide +kernel : merges 11 1239 15 15 = true) t

/-- (2;1,4): `k ≡ 2775 mod 2^12`, meeting at clock 16. -/
theorem row214_2775 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (10 + 144 * (2775 + 2 ^ 12 * t)) ↔ P (9 * (10 + 144 * (2775 + 2 ^ 12 * t)) - 1) :=
  q_of_merges hp (by decide +kernel : merges 12 2775 16 16 = true) t

/-- (3;0,3): `k ≡ 11 mod 2^6`, meeting at clock 10. -/
theorem row303_11 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (91 + 144 * (11 + 2 ^ 6 * t)) ↔ P (9 * (91 + 144 * (11 + 2 ^ 6 * t)) - 1) :=
  q_of_mergesRow hp (by norm_num) (by decide +kernel : mergesRow 91 144 6 11 10 10 = true) t

/-- (3;0,3): `k ≡ 8 mod 2^7`, meeting at clock 11. -/
theorem row303_8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (91 + 144 * (8 + 2 ^ 7 * t)) ↔ P (9 * (91 + 144 * (8 + 2 ^ 7 * t)) - 1) :=
  q_of_mergesRow hp (by norm_num) (by decide +kernel : mergesRow 91 144 7 8 11 11 = true) t

/-- (3;0,3): `k ≡ 123 mod 2^7`, meeting at clock 11. -/
theorem row303_123 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (91 + 144 * (123 + 2 ^ 7 * t)) ↔ P (9 * (91 + 144 * (123 + 2 ^ 7 * t)) - 1) :=
  q_of_mergesRow hp (by norm_num) (by decide +kernel : mergesRow 91 144 7 123 11 11 = true) t

/-- The single point `B = 10 + 144 · 1239 = 178426` of the first (2;1,4) class. -/
theorem row214_point {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    P 178426 ↔ P 1605833 := by
  have h := row214_1239 hp 0
  norm_num at h
  exact h

#print axioms row214_point
#print axioms row303_123
end CollatzConjecture.WholeClassFirstMergers
