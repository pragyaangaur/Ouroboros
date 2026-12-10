import Collatz.Ledger.MixedResiduesMore

/-! # (3;0,3) H = 4: cell merge identities and the −5-cycle half-lap (n-3c0588be50)

`T = shortcutStep`. (1)–(3): the r = 0, H = 1 and r = 4, H = 1/H = 5 merge identities, each an
exact affine identity proved step by step (every parity is constant in `k`). (4)–(5): the
half-lap onto the −5 cycle. (6): the r = 4 entry through the odd tower. -/

namespace CollatzConjecture.TriplingThreeZeroThreeMerge
open CollatzConjecture

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

theorem merge1 (k : ℕ) : shortcutStep^[8] (554 + 768*k) = shortcutStep^[8] (184 + 256*k) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (554+768*k) = 277+384*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (277+384*k) = 416+576*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (416+576*k) = 208+288*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (208+288*k) = 104+144*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (104+144*k) = 52+72*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (52+72*k) = 26+36*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (26+36*k) = 13+18*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (13+18*k) = 20+27*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (184+256*k) = 92+128*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (92+128*k) = 46+64*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (46+64*k) = 23+32*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (23+32*k) = 35+48*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (35+48*k) = 53+72*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (53+72*k) = 80+108*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (80+108*k) = 40+54*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (40+54*k) = 20+27*k by rw [step_even (by omega)]; omega]

theorem merge2 (k : ℕ) : shortcutStep^[8] (1322 + 2304*k) = shortcutStep^[8] (146 + 256*k) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (1322+2304*k) = 661+1152*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (661+1152*k) = 992+1728*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (992+1728*k) = 496+864*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (496+864*k) = 248+432*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (248+432*k) = 124+216*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (124+216*k) = 62+108*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (62+108*k) = 31+54*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (31+54*k) = 47+81*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (146+256*k) = 73+128*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (73+128*k) = 110+192*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (110+192*k) = 55+96*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (55+96*k) = 83+144*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (83+144*k) = 125+216*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (125+216*k) = 188+324*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (188+324*k) = 94+162*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (94+162*k) = 47+81*k by rw [step_even (by omega)]; omega]

theorem merge3 (k : ℕ) : shortcutStep^[10] (4256 + 9216*k) = shortcutStep^[10] (472 + 1024*k) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (4256+9216*k) = 2128+4608*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (2128+4608*k) = 1064+2304*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1064+2304*k) = 532+1152*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (532+1152*k) = 266+576*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (266+576*k) = 133+288*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (133+288*k) = 200+432*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (200+432*k) = 100+216*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (100+216*k) = 50+108*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (50+108*k) = 25+54*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (25+54*k) = 38+81*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (472+1024*k) = 236+512*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (236+512*k) = 118+256*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (118+256*k) = 59+128*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (59+128*k) = 89+192*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (89+192*k) = 134+288*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (134+288*k) = 67+144*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (67+144*k) = 101+216*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (101+216*k) = 152+324*k by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (152+324*k) = 76+162*k by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (76+162*k) = 38+81*k by rw [step_even (by omega)]; omega]

/-- (4) Half-lap onto the −5 cycle, first half: `T² (4a−5) = 9a−10` for `a ≥ 2`. -/
theorem half_lap_four (a : ℕ) (ha : 2 ≤ a) : shortcutStep^[2] (4*a - 5) = 9*a - 10 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (4*a - 5) = 6*a - 7 by rw [step_odd (by omega)]; omega]
  rw [step_odd (by omega)]; omega

/-- (5) `T³ (8a−10) = 9a−10` for `a ≥ 2`. -/
theorem half_lap_eight (a : ℕ) (ha : 2 ≤ a) : shortcutStep^[3] (8*a - 10) = 9*a - 10 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (8*a - 10) = 4*a - 5 by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (4*a - 5) = 6*a - 7 by rw [step_odd (by omega)]; omega]
  rw [step_odd (by omega)]; omega

/-- Odd tower: `T^[J] (2^J s − 1) = 3^J s − 1` for `s ≥ 1`. -/
theorem odd_tower : ∀ (J s : ℕ), 1 ≤ s → shortcutStep^[J] (2^J*s - 1) = 3^J*s - 1 := by
  intro J
  induction J with
  | zero => intro s _; simp
  | succ J ih =>
    intro s hs
    rw [Function.iterate_succ_apply]
    have hp : 1 ≤ 2^J*s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : shortcutStep (2^(J+1)*s - 1) = 2^J*(3*s) - 1 := by
      rw [show 2^(J+1)*s = 2*(2^J*s) by ring, show 2^J*(3*s) = 3*(2^J*s) by ring]
      generalize 2^J*s = X at hp ⊢
      rw [step_odd (by omega)]; omega
    rw [h1, ih (3*s) (by omega), pow_succ, mul_assoc]

/-- (6) The r = 4 entry: if `t` is odd, `81 ∣ t` and `2^J t = 3^(7n+8) μ − 81`, then
`T^[J] (3^(7n+6) μ − 10) = 3^J (t/9) − 1`. -/
theorem r4_entry (n μ J t : ℕ) (ht : t % 2 = 1) (h81 : 81 ∣ t)
    (he : 2^J*t = 3^(7*n+8)*μ - 81) :
    shortcutStep^[J] (3^(7*n+6)*μ - 10) = 3^J*(t/9) - 1 := by
  obtain ⟨u, rfl⟩ := h81
  have hu : 1 ≤ u := by omega
  have e1 : 2^J*(81*u) = 81*(2^J*u) := by ring
  have e2 : 3^(7*n+8)*μ = 9*(3^(7*n+6)*μ) := by
    rw [show 7*n+8 = (7*n+6)+2 by ring, pow_add]; ring
  have e3 : 2^J*(9*u) = 9*(2^J*u) := by ring
  rw [e1, e2] at he
  have hx : 3^(7*n+6)*μ - 10 = 2^J*(9*u) - 1 := by
    rw [e3]; generalize 2^J*u = X at he ⊢; generalize 3^(7*n+6)*μ = A at he ⊢; omega
  rw [hx, odd_tower J (9*u) (by omega), show 81*u/9 = 9*u by omega]

#print axioms merge1
#print axioms merge2
#print axioms merge3
#print axioms half_lap_four
#print axioms half_lap_eight
#print axioms r4_entry
end CollatzConjecture.TriplingThreeZeroThreeMerge
