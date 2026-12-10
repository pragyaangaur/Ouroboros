import Mathlib
namespace CollatzConjecture
def shortcutStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2
end CollatzConjecture
namespace CollatzConjecture.X
open CollatzConjecture
set_option profiler true
set_option profiler.threshold 2000
theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- A run of `j` odd steps: `T^j (2^j m - 1) = 3^j m - 1`. -/
theorem odd_run : ∀ (j m : ℕ), 0 < m →
    shortcutStep^[j] (2 ^ j * m - 1) = 3 ^ j * m - 1 := by
  intro j
  induction j with
  | zero => intro m _; simp
  | succ j ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    have e : shortcutStep (2 ^ (j + 1) * m - 1) = 2 ^ j * (3 * m) - 1 := by
      have hpos : 0 < 2 ^ j * m := Nat.mul_pos (by positivity) hm
      rw [show 2 ^ (j + 1) * m = 2 * (2 ^ j * m) by ring,
        show 2 ^ j * (3 * m) = 3 * (2 ^ j * m) by ring]
      generalize 2 ^ j * m = Y at hpos ⊢
      rw [step_odd (by omega)]; omega
    rw [e, ih (3 * m) (by omega), pow_succ]; ring_nf

/-- One lap `1 + 4A ↦ 2 + 6A ↦ 1 + 3A`. -/
theorem lap (A : ℕ) : shortcutStep (shortcutStep (1 + 4 * A)) = 1 + 3 * A := by
  rw [step_odd (x := 1 + 4 * A) (by omega), show (3 * (1 + 4 * A) + 1) / 2 = 2 + 6 * A by omega,
    step_even (by omega)]; omega

theorem laps : ∀ (i j r : ℕ),
    shortcutStep^[2 * i] (1 + 3 ^ j * (4 ^ i * r)) = 1 + 3 ^ (j + i) * r := by
  intro i
  induction i with
  | zero => intro j r; simp
  | succ i ih =>
    intro j r
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Function.iterate_succ_apply,
      Function.iterate_succ_apply,
      show 1 + 3 ^ j * (4 ^ (i + 1) * r) = 1 + 4 * (3 ^ j * (4 ^ i * r)) by ring, lap,
      show 1 + 3 * (3 ^ j * (4 ^ i * r)) = 1 + 3 ^ (j + 1) * (4 ^ i * r) by ring, ih]
    ring_nf

/-- The lower trace `HOHHOHO`: `T^7 B = 1 + q` when `27 B + 2 = 128 q`. -/
end CollatzConjecture.X
