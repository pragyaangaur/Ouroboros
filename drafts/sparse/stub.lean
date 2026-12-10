import Mathlib
namespace CollatzConjecture
def shortcutStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2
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
theorem low_trace {B s : ℕ} (h : 27 * B + 2 = 128 * (128 * s)) :
    shortcutStep^[7] B = 1 + 128 * s := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_even (x := B) (by omega)]
  have h1 : 27 * (B / 2) + 1 = 64 * (128 * s) := by omega
  generalize B / 2 = v at h1
  rw [step_odd (x := v) (by omega)]
  have h2 : 27 * ((3 * v + 1) / 2) = 96 * (128 * s) + 12 := by omega
  generalize (3 * v + 1) / 2 = v at h2
  rw [step_even (x := v) (by omega)]
  have h3 : 27 * (v / 2) = 48 * (128 * s) + 6 := by omega
  generalize v / 2 = v at h3
  rw [step_even (x := v) (by omega)]
  have h4 : 27 * (v / 2) = 24 * (128 * s) + 3 := by omega
  generalize v / 2 = v at h4
  rw [step_odd (x := v) (by omega)]
  have h5 : 27 * ((3 * v + 1) / 2) = 36 * (128 * s) + 18 := by omega
  generalize (3 * v + 1) / 2 = v at h5
  rw [step_even (x := v) (by omega)]
  have h6 : 27 * (v / 2) = 18 * (128 * s) + 9 := by omega
  generalize v / 2 = v at h6
  rw [step_odd (x := v) (by omega)]
  omega

/-- `T^2 (9B - 1) = 32 q - 1`. -/
theorem up_trace {B s : ℕ} (h : 27 * B + 2 = 128 * (128 * s)) (hq1 : 1 ≤ s) :
    shortcutStep^[2] (9 * B - 1) = 32 * (128 * s) - 1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_odd (x := 9 * B - 1) (by omega)]
  have h1 : 27 * ((3 * (9 * B - 1) + 1) / 2) + 54 = 1728 * (128 * s) := by omega
  generalize (3 * (9 * B - 1) + 1) / 2 = v at h1
  rw [step_even (x := v) (by omega)]; omega

/-- `T^7 (32B - 6) = 32 q - 1` (the inverse word `DIIDDID` read forward). -/
theorem z_trace {B s : ℕ} (h : 27 * B + 2 = 128 * (128 * s)) (hq1 : 1 ≤ s) :
    shortcutStep^[7] (32 * B - 6) = 32 * (128 * s) - 1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_even (x := 32 * B - 6) (by omega)]
  have h1 : 27 * ((32 * B - 6) / 2) + 113 = 2048 * (128 * s) := by omega
  generalize (32 * B - 6) / 2 = v at h1
  rw [step_odd (x := v) (by omega)]
  have h2 : 27 * ((3 * v + 1) / 2) + 156 = 3072 * (128 * s) := by omega
  generalize (3 * v + 1) / 2 = v at h2
  rw [step_even (x := v) (by omega)]
  have h3 : 27 * (v / 2) + 78 = 1536 * (128 * s) := by omega
  generalize v / 2 = v at h3
  rw [step_even (x := v) (by omega)]
  have h4 : 27 * (v / 2) + 39 = 768 * (128 * s) := by omega
  generalize v / 2 = v at h4
  rw [step_odd (x := v) (by omega)]
  have h5 : 27 * ((3 * v + 1) / 2) + 45 = 1152 * (128 * s) := by omega
  generalize (3 * v + 1) / 2 = v at h5
  rw [step_odd (x := v) (by omega)]
  have h6 : 27 * ((3 * v + 1) / 2) + 54 = 1728 * (128 * s) := by omega
  generalize (3 * v + 1) / 2 = v at h6
  rw [step_even (x := v) (by omega)]; omega

/-- **Both arms land in the paid interval.** For `27 B + 2 = 2^L`, `L ≥ 199` and
`3^53 ∣ 32 B - 5`, the comparison `P B ↔ P (9B - 1)` follows from the interval labels
`38·1769481·x < B → (P x ↔ P 1)` (the accepted original-Below interval). -/
theorem arms_of_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B L m : ℕ}
    (hL : 199 ≤ L) (hB : 27 * B + 2 = 2 ^ L) (hm : 32 * B - 5 = 3 ^ 53 * m)
    (lab : ∀ x, 0 < x → 38 * 1769481 * x < B → (P x ↔ P 1)) :
    P B ↔ P (9 * B - 1) := by
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 199 := ⟨L - 199, by omega⟩
  have r1 : 1 ≤ 2 ^ (K + 72) := Nat.one_le_two_pow
  have s1 : 1 ≤ 2 ^ (K + 185) := Nat.one_le_two_pow
  have hq : 2 ^ (K + 199) = 128 * (128 * 2 ^ (K + 185)) := by
    rw [show K + 199 = 7 + 7 + (K + 185) by ring, pow_add, pow_add]; norm_num; ring
  have e : 128 * 2 ^ (K + 185) = 4 ^ 60 * 2 ^ (K + 72) := by
    rw [show K + 185 = 113 + (K + 72) by ring, pow_add, show (4 : ℕ) ^ 60 = 2 ^ 120 by norm_num,
      ← mul_assoc]; norm_num
  rw [hq] at hB
  -- lower arm
  have lowB : P B ↔ P (1 + 3 ^ 60 * 2 ^ (K + 72)) := by
    rw [iter_label hp 7 B, low_trace hB, e, iter_label hp 120 (1 + 4 ^ 60 * 2 ^ (K + 72))]
    have := laps 60 0 (2 ^ (K + 72))
    simp only [pow_zero, one_mul, zero_add] at this
    rw [this]
  have g1 : 2 * 38 * 1769481 * 27 * 3 ^ 60 ≤ 128 * 4 ^ 60 := by norm_num
  have lowPay : 38 * 1769481 * (1 + 3 ^ 60 * 2 ^ (K + 72)) < B := by
    have k := Nat.mul_le_mul_right (2 ^ (K + 72)) g1
    have x1 : 1 ≤ 3 ^ 60 * 2 ^ (K + 72) := Nat.mul_pos (by positivity) r1
    rw [e] at hB
    have hB' : 27 * B + 2 = 128 * 4 ^ 60 * 2 ^ (K + 72) := by rw [hB]; ring
    have k' : 2 * 38 * 1769481 * 27 * (3 ^ 60 * 2 ^ (K + 72)) ≤ 128 * 4 ^ 60 * 2 ^ (K + 72) := by
      rw [← mul_assoc]; exact k
    generalize (3 : ℕ) ^ 60 * 2 ^ (K + 72) = X at x1 k' ⊢
    generalize 128 * 4 ^ 60 * 2 ^ (K + 72) = Y at hB' k'
    omega
  -- upper arm
  have m1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have upY : P (9 * B - 1) ↔ P (2 ^ 53 * m - 1) := by
    rw [iter_label hp 2, up_trace hB s1, iter_label hp 53 (2 ^ 53 * m - 1),
      odd_run 53 m m1, ← hm, show 32 * B - 5 - 1 = 32 * B - 6 by omega,
      iter_label hp 7 (32 * B - 6), z_trace hB s1]
  have g2 : 38 * 1769481 * 32 * 2 ^ 53 ≤ 3 ^ 53 := by norm_num
  have upPay : 38 * 1769481 * (2 ^ 53 * m - 1) < B := by
    have k := Nat.mul_le_mul_right m g2
    have y1 : 1 ≤ 2 ^ 53 * m := Nat.mul_pos (by positivity) m1
    have hm' : 32 * B = 3 ^ 53 * m + 5 := by omega
    generalize (2 : ℕ) ^ 53 * m = Y at y1 k ⊢
    generalize (3 : ℕ) ^ 53 * m = Z at k hm'
    have : 38 * 1769481 * (Y - 1) ≤ 38 * 1769481 * Y := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have y0 : 0 < 2 ^ 53 * m - 1 := by
    have : 2 ≤ 2 ^ 53 * m := le_trans (by norm_num) (Nat.mul_le_mul_left _ m1)
    omega
  rw [lowB, upY, lab _ (by omega) lowPay, lab _ y0 upPay]

#print axioms arms_of_labels
end CollatzConjecture
