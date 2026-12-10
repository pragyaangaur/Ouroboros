import Collatz.Community.Ledger.TriplingOneFamilyOriginalBelowInterval

/-! # Both original-Below labels on actual sparse Mersenne parents (n-1f100be869)

For `27 B + 2 = 2^L`, `L ≥ 199` and `3^53 ∣ 32 B - 5`: the lower arm `HOHHOHO` plus 60 laps lands
at `1 + 3^60 2^(L-127)`, the upper arm `T^2 (9B-1) = T^7 (32B-6)` and 53 odd inverses land at
`2^53 (32B-5)/3^53 - 1`; both are inside the accepted one-family interval. -/

namespace CollatzConjecture.SparseMersenneBothArms
open CollatzConjecture TriplingOneFamilyOriginalBelowInterval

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
    rw [iter_label hp 7 B, low_trace hB, e, iter_label hp (2 * 60) (1 + 4 ^ 60 * 2 ^ (K + 72))]
    have := laps 60 0 (2 ^ (K + 72))
    rw [pow_zero, one_mul, zero_add] at this
    rw [this]
  have g1 : 2 * 38 * 1769481 * 27 * 3 ^ 60 ≤ 128 * 4 ^ 60 := by norm_num
  have lowPay : 38 * 1769481 * (1 + 3 ^ 60 * 2 ^ (K + 72)) < B := by
    rw [e] at hB
    generalize hX : 2 ^ (K + 72) = X at hB ⊢
    have x1 : 1 ≤ X := hX ▸ r1
    generalize hc1 : (3 : ℕ) ^ 60 = c1 at g1 ⊢
    generalize hc2 : (4 : ℕ) ^ 60 = c2 at g1 hB
    have c1p : 2 ≤ c1 := hc1 ▸ (by norm_num)
    have k := Nat.mul_le_mul_right X g1
    have hB2 : 27 * B + 2 = 128 * (c2 * X) := by rw [hB]
    have hk2 : 2 * 38 * 1769481 * 27 * (c1 * X) ≤ 128 * (c2 * X) := by
      calc 2 * 38 * 1769481 * 27 * (c1 * X) = 2 * 38 * 1769481 * 27 * c1 * X := by ring
        _ ≤ 128 * c2 * X := k
        _ = 128 * (c2 * X) := by ring
    have u1 : 2 ≤ c1 * X := le_trans c1p (Nat.le_mul_of_pos_right c1 (by omega))
    generalize c1 * X = U at hk2 u1 ⊢
    generalize c2 * X = W at hB2 hk2
    omega
  -- upper arm
  have m1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h, mul_zero] at hm
      have hb := lowPay
      generalize 38 * 1769481 * (1 + 3 ^ 60 * 2 ^ (K + 72)) = q at hb
      clear * - hm hb
      omega
    · exact h
  have upY : P (9 * B - 1) ↔ P (2 ^ 53 * m - 1) := by
    rw [iter_label hp 2, up_trace hB s1, iter_label hp 53 (2 ^ 53 * m - 1),
      odd_run 53 m m1, ← hm, show 32 * B - 5 - 1 = 32 * B - 6 by rw [Nat.sub_sub],
      iter_label hp 7 (32 * B - 6), z_trace hB s1]
  have g2 : 38 * 1769481 * 32 * 2 ^ 53 ≤ 3 ^ 53 := by norm_num
  have upPay : 38 * 1769481 * (2 ^ 53 * m - 1) < B := by
    have hm' : 32 * B = 3 ^ 53 * m + 5 := by
      have hb := lowPay
      generalize 38 * 1769481 * (1 + 3 ^ 60 * 2 ^ (K + 72)) = q at hb
      generalize 3 ^ 53 * m = Z at hm ⊢
      clear * - hm hb
      omega
    generalize ha : (2 : ℕ) ^ 53 = a at g2 ⊢
    generalize hb : (3 : ℕ) ^ 53 = b at g2 hm'
    have k := Nat.mul_le_mul_right m g2
    have k' : 38 * 1769481 * 32 * (a * m) ≤ b * m := by
      calc 38 * 1769481 * 32 * (a * m) = 38 * 1769481 * 32 * a * m := by ring
        _ ≤ b * m := k
    generalize a * m = Y at k' ⊢
    generalize b * m = Z at k' hm'
    clear * - k' hm'
    omega
  have y0 : 0 < 2 ^ 53 * m - 1 := by
    have : 2 ≤ 2 ^ 53 * m := le_trans (by norm_num) (Nat.mul_le_mul_left _ m1)
    generalize 2 ^ 53 * m = Y at this ⊢
    clear * - this
    omega
  rw [lowB, upY, lab _ (by positivity) lowPay, lab _ y0 upPay]


/-- The comparison at the original Below, via `one_family_low`. -/
theorem sparse_arms {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ c, V c ≤ 1769481 * c) {B L m : ℕ} (floor : B ≤ V B)
    (below : TriplingAgreementBelowWith V P B)
    (hL : 199 ≤ L) (hB : 27 * B + 2 = 2 ^ L) (hm : 32 * B - 5 = 3 ^ 53 * m) :
    P B ↔ P (9 * B - 1) :=
  arms_of_labels hp hL hB hm (one_family_low hp cap floor below)

#print axioms arms_of_labels
#print axioms sparse_arms
end CollatzConjecture.SparseMersenneBothArms
