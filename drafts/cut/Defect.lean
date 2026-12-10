import Mathlib

namespace CollatzConjecture

def wordNumerator : List ℕ → ℕ
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * wordNumerator w

inductive AffineWord : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : AffineWord [] x x
  | cons {a : ℕ} {w : List ℕ} {x y z : ℕ} :
      2 ^ a * y = 3 * x + 1 → AffineWord w y z → AffineWord (a :: w) x z

theorem wordNumerator_append (u v : List ℕ) :
    wordNumerator (u ++ v) = 3 ^ v.length * wordNumerator u + 2 ^ u.sum * wordNumerator v := by
  induction u with
  | nil => simp [wordNumerator]
  | cons a u ih =>
    simp [wordNumerator, List.length_append, pow_add, ih]
    ring

theorem affineWord_formula {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    2 ^ w.sum * y = 3 ^ w.length * x + wordNumerator w := by
  induction h with
  | nil x => simp [wordNumerator]
  | @cons a w x y z hstep _ ih =>
    simp only [List.sum_cons, List.length_cons, wordNumerator, pow_add, pow_succ]
    calc
      2 ^ a * 2 ^ w.sum * z = 2 ^ a * (2 ^ w.sum * z) := by ring
      _ = 2 ^ a * (3 ^ w.length * y + wordNumerator w) := by rw [ih]
      _ = 3 ^ w.length * (2 ^ a * y) + 2 ^ a * wordNumerator w := by ring
      _ = _ := by rw [hstep]; ring

end CollatzConjecture

/-! ---- new content ---- -/
namespace CollatzConjecture.CarrierDefectSign
open CollatzConjecture

/-- With every letter at least 1: `c(w) * 2^L + 2^S * 2^L ≤ 2^S * 3^L`. -/
theorem numerator_bound : ∀ w : List ℕ, (∀ a ∈ w, 1 ≤ a) →
    wordNumerator w * 2 ^ w.length + 2 ^ w.sum * 2 ^ w.length ≤ 2 ^ w.sum * 3 ^ w.length := by
  intro w
  induction w with
  | nil => intro _; simp [wordNumerator]
  | cons a w ih =>
    intro hw
    have ha : 1 ≤ a := hw a (by simp)
    have ih' := ih (fun b hb => hw b (by simp [hb]))
    have hS : w.length ≤ w.sum := by
      have := List.length_le_sum_of_one_le w (fun b hb => hw b (by simp [hb]))
      exact this
    simp only [wordNumerator, List.length_cons, List.sum_cons]
    -- write everything in X = 2^L, Y = 3^L, Z = 2^S, A = 2^a
    have hA : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hXZ : 2 ^ w.length ≤ 2 ^ w.sum := Nat.pow_le_pow_right (by norm_num) hS
    rw [pow_succ, pow_succ, pow_add]
    generalize 2 ^ w.length = X at *
    generalize 3 ^ w.length = Y at *
    generalize 2 ^ w.sum = Z at *
    generalize 2 ^ a = A at *
    generalize wordNumerator w = c at *
    -- goal: (Y + A*c)*(X*2) + A*Z*(X*2) ≤ A*Z*(Y*3)
    have h1 : X * Y * 2 ≤ A * Z * Y := by
      have := Nat.mul_le_mul hA hXZ
      nlinarith [Nat.zero_le Y]
    nlinarith

/-- **No ascent below the root.** If `x` follows the contracting word `w` twice in a row
(`AffineWord (w ++ w) x z`), letters at least 1, then `c(w) ≤ (2^S - 3^L) x`, that is
`x ≥ cycleRoot w`: the carrier defect is never negative on an actual stretch of length ≥ 2. -/
theorem root_le_of_twice {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    (hc : 3 ^ w.length < 2 ^ w.sum) {x z : ℕ} (h : AffineWord (w ++ w) x z) :
    (wordNumerator w : ℤ) ≤ ((2 : ℤ) ^ w.sum - 3 ^ w.length) * x := by
  have f := affineWord_formula h
  rw [wordNumerator_append, List.sum_append, List.length_append] at f
  have nb := numerator_bound w hw
  set c := wordNumerator w
  set S := w.sum
  set L := w.length
  by_contra hneg
  push_neg at hneg
  -- integer identity: 2^(2S) (D z - c) = 3^(2L) (D x - c)
  have fz : ((2 : ℤ) ^ (S + S)) * z = 3 ^ (L + L) * x + (3 ^ L * c + 2 ^ S * c) := by
    exact_mod_cast f
  have key : ((2 : ℤ) ^ (S + S)) * (c - (2 ^ S - 3 ^ L) * z) =
      3 ^ (L + L) * (c - (2 ^ S - 3 ^ L) * x) := by
    rw [pow_add, pow_add] at fz ⊢
    linear_combination (-(2 : ℤ) ^ S + 3 ^ L) * fz
  -- so 2^(2S) divides 3^(2L) * (c - D x), hence divides c - D x
  have hpos : 0 < (c : ℤ) - (2 ^ S - 3 ^ L) * x := by linarith
  have hdvd : ((2 : ℤ) ^ (S + S)) ∣ (c : ℤ) - (2 ^ S - 3 ^ L) * x := by
    have h1 : ((2 : ℤ) ^ (S + S)) ∣ 3 ^ (L + L) * ((c : ℤ) - (2 ^ S - 3 ^ L) * x) :=
      ⟨_, key.symm⟩
    have cop : IsCoprime ((2 : ℤ) ^ (S + S)) (3 ^ (L + L)) := by
      apply IsCoprime.pow; norm_num [Int.isCoprime_iff_gcd_eq_one]
    exact cop.dvd_of_dvd_mul_left h1
  have hle := Int.le_of_dvd hpos hdvd
  -- but c - D x ≤ c < 2^(2S)
  have hDx : 0 ≤ ((2 : ℤ) ^ S - 3 ^ L) * x := by
    have : (3 : ℤ) ^ L < 2 ^ S := by exact_mod_cast hc
    positivity
  have hc2 : (c : ℤ) < 2 ^ (S + S) := by
    have nb' : (c : ℤ) * 2 ^ L + 2 ^ S * 2 ^ L ≤ 2 ^ S * 3 ^ L := by exact_mod_cast nb
    have h3 : (3 : ℤ) ^ L < 2 ^ S := by exact_mod_cast hc
    have h2L : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have h2S : (0 : ℤ) < 2 ^ S := by positivity
    rw [pow_add]
    nlinarith
  linarith

#print axioms root_le_of_twice
end CollatzConjecture.CarrierDefectSign
