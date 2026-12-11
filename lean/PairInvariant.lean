import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# Pair invariant for `(x, 9x-1)` and the equal-state one-helper criterion

From note n-f3a4c72348 (Lemma 1 and Theorem 2), with the author's correction: two states count as
equal when they agree up to a common power of 3. `pairState x j` is a computable state
`(a, b, D)` such that `3^a * T^[j] (9x-1) = 3^b * T^[j] x + D` (`pair_invariant`).
`one_helper_of_equivalent_state` turns a one-helper meet word into an orbit identity plus a
decidable state comparison.
-/

namespace CollatzConjecture.PairInvariant

/-- One step of the state machine, fed the parity of the current `T^[j] x`. -/
def pairStep (odd : Bool) : ℕ × ℕ × ℤ → ℕ × ℕ × ℤ
  | (a, b, D) =>
    if odd then
      if D % 2 = 0 then (a, b, (3*D + 3^a - 3^b)/2) else (a+1, b, (3*D - 3^b)/2)
    else
      if D % 2 = 0 then (a, b, D/2) else (a, b+1, (3*D + 3^a)/2)

/-- The state after feeding the parities of `x, T x, ..., T^[j-1] x`, from `(0, 2, -1)`. -/
def pairState (x : ℕ) : ℕ → ℕ × ℕ × ℤ
  | 0 => (0, 2, -1)
  | j+1 => pairStep (decide (shortcutStep^[j] x % 2 = 1)) (pairState x j)

theorem T_even (m : ℕ) : shortcutStep (2*m) = m := by
  rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega

theorem T_odd (m : ℕ) : shortcutStep (2*m+1) = 3*m+2 := by
  rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega

theorem ps1 (a b : ℕ) (e : ℤ) : pairStep false (a, b, 2*e) = (a, b, (2*e)/2) := by
  simp only [pairStep]; (try split_ifs) <;> first | rfl | omega | simp_all | (exfalso; omega)

theorem ps2 (a b : ℕ) (e : ℤ) :
    pairStep false (a, b, 2*e+1) = (a, b+1, (3*(2*e+1) + 3^a)/2) := by
  simp only [pairStep]; (try split_ifs) <;> first | rfl | omega | simp_all | (exfalso; omega)

theorem ps3 (a b : ℕ) (e : ℤ) :
    pairStep true (a, b, 2*e) = (a, b, (3*(2*e) + 3^a - 3^b)/2) := by
  simp only [pairStep]; (try split_ifs) <;> first | rfl | omega | simp_all | (exfalso; omega)

theorem ps4 (a b : ℕ) (e : ℤ) :
    pairStep true (a, b, 2*e+1) = (a+1, b, (3*(2*e+1) - 3^b)/2) := by
  simp only [pairStep]; (try split_ifs) <;> first | rfl | omega | simp_all | (exfalso; omega)

/-- One step preserves the invariant. -/
theorem step_inv (a b : ℕ) (D : ℤ) (v y : ℕ) (h : (3:ℤ)^a * y = 3^b * v + D) :
    (3:ℤ)^(pairStep (decide (v % 2 = 1)) (a, b, D)).1 * (shortcutStep y : ℤ)
      = 3^(pairStep (decide (v % 2 = 1)) (a, b, D)).2.1 * (shortcutStep v : ℤ)
        + (pairStep (decide (v % 2 = 1)) (a, b, D)).2.2 := by
  obtain ⟨k, hk⟩ := Odd.pow (n := a) (⟨1, by norm_num⟩ : Odd (3:ℤ))
  obtain ⟨l, hl⟩ := Odd.pow (n := b) (⟨1, by norm_num⟩ : Odd (3:ℤ))
  have hpar : 2*(k*(y:ℤ)) + y = 2*(l*(v:ℤ)) + v + D := by
    rw [hk, hl] at h; linear_combination h
  obtain ⟨v', rfl | rfl⟩ := Nat.even_or_odd' v <;>
  obtain ⟨y', rfl | rfl⟩ := Nat.even_or_odd' y <;>
  obtain ⟨e, rfl | rfl⟩ := Int.even_or_odd' D <;>
  push_cast at hpar h
  · rw [decide_eq_false (show ¬ (2*v') % 2 = 1 by omega), ps1]; dsimp only
    rw [T_even, T_even, show (2*e)/2 = e by omega]
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ) ≠ 0); linear_combination h
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (2*v') % 2 = 1 by omega), ps2]; dsimp only
    rw [T_odd, T_even, show (3*(2*e+1) + (3:ℤ)^a)/2 = 3*e+k+2 by rw [hk]; omega, pow_succ]
    push_cast
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ) ≠ 0); linear_combination 3*h + hk
  · exfalso; omega
  · rw [decide_eq_true (show (2*v'+1) % 2 = 1 by omega), ps4]; dsimp only
    rw [T_even, T_odd, show (3*(2*e+1) - (3:ℤ)^b)/2 = 3*e+1-l by rw [hl]; omega, pow_succ]
    push_cast
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ) ≠ 0); linear_combination 3*h - hl
  · rw [decide_eq_true (show (2*v'+1) % 2 = 1 by omega), ps3]; dsimp only
    rw [T_odd, T_odd, show (3*(2*e) + (3:ℤ)^a - 3^b)/2 = 3*e+k-l by rw [hk, hl]; omega]
    push_cast
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ) ≠ 0); linear_combination 3*h + hk - hl
  · exfalso; omega

/-- (A) The pair invariant. -/
theorem pair_invariant (x j : ℕ) (hx : 0 < x) :
    (3:ℤ)^(pairState x j).1 * (shortcutStep^[j] (9*x-1) : ℤ)
      = 3^(pairState x j).2.1 * (shortcutStep^[j] x : ℤ) + (pairState x j).2.2 := by
  induction j with
  | zero =>
    have e : ((9*x-1 : ℕ) : ℤ) = 9*(x:ℤ) - 1 := by omega
    simp only [pairState, Function.iterate_zero, id_eq]
    rw [e]; ring
  | succ j ih =>
    simp only [pairState]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize pairState x j = s at ih ⊢
    obtain ⟨a, b, D⟩ := s
    exact step_inv a b D _ _ ih

theorem iter_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- (B) The one-helper criterion, with states equal up to a common power of 3. -/
theorem one_helper_of_equivalent_state {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B n j m : ℕ) (hB : 0 < B) (hn : 0 < n) (meet : shortcutStep^[m] n = shortcutStep^[j] B)
    (hab : (pairState n m).2.1 + (pairState B j).1 = (pairState B j).2.1 + (pairState n m).1)
    (hD : (pairState n m).2.2 * 3^(pairState B j).1 = (pairState B j).2.2 * 3^(pairState n m).1)
    (call : P n ↔ P (9*n-1)) : P B ↔ P (9*B-1) := by
  have i1 := pair_invariant n m hn
  have i2 := pair_invariant B j hB
  rw [meet] at i1
  generalize pairState n m = s1 at i1 hab hD
  generalize pairState B j = s2 at i2 hab hD
  obtain ⟨a1, b1, D1⟩ := s1
  obtain ⟨a2, b2, D2⟩ := s2
  dsimp only at i1 i2 hab hD
  have e1 : (3:ℤ)^(a1+a2) * (shortcutStep^[m] (9*n-1) : ℤ)
      = 3^(b1+a2) * (shortcutStep^[j] B : ℤ) + D1 * 3^a2 := by
    rw [pow_add, pow_add]; linear_combination (3:ℤ)^a2 * i1
  have e2 : (3:ℤ)^(a1+a2) * (shortcutStep^[j] (9*B-1) : ℤ)
      = 3^(b2+a1) * (shortcutStep^[j] B : ℤ) + D2 * 3^a1 := by
    rw [pow_add, pow_add]; linear_combination (3:ℤ)^a1 * i2
  have hy : (shortcutStep^[m] (9*n-1) : ℤ) = shortcutStep^[j] (9*B-1) := by
    apply mul_left_cancel₀ (pow_ne_zero (a1+a2) (by norm_num : (3:ℤ) ≠ 0))
    rw [e1, e2, hab, hD]
  have hy' : shortcutStep^[m] (9*n-1) = shortcutStep^[j] (9*B-1) := by exact_mod_cast hy
  rw [iter_iff inv j B, ← meet, ← iter_iff inv m n, call, iter_iff inv m (9*n-1), hy',
    ← iter_iff inv j (9*B-1)]

/-- (C) Sanity instance, in the corrected form. -/
theorem sanity_states : pairState 58558393396 31 = (8, 11, -104976) ∧
    pairState 618305428 7 = (2, 5, -144) := by decide +kernel

theorem sanity_equivalent :
    (pairState 58558393396 31).2.1 + (pairState 618305428 7).1
        = (pairState 618305428 7).2.1 + (pairState 58558393396 31).1 ∧
      (pairState 58558393396 31).2.2 * 3^(pairState 618305428 7).1
        = (pairState 618305428 7).2.2 * 3^(pairState 58558393396 31).1 := by
  rw [sanity_states.1, sanity_states.2]; decide

end CollatzConjecture.PairInvariant

#print axioms CollatzConjecture.PairInvariant.one_helper_of_equivalent_state
#print axioms CollatzConjecture.PairInvariant.sanity_equivalent
