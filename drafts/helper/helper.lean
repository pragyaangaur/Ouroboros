import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! # The one-gate helper `c` on `t ≡ 796 mod 2187` lies in the actual sparse set

`N = 37 + 162 t`, `c = (2^(N+11) - 17110)/59049`. Ray 0 of `paperRequests` (`⟨615,576,154,144⟩`)
has source `4c - 1`. Its orbit is `4c-1 → 6c-1 → 9c-1`, then the word `OHOOOOHOHHOOH` to
`2^(N-2) - 1`, never below `4c - 1`, and then the odd tower stays above `2^(N-2) - 1`. -/

namespace CollatzConjecture.OneGateHelperSparse
open CollatzConjecture SparseExponentialFamily TriplingMersenneSupport

theorem step_even' {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd' {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

theorem drops_step {n f x : ℕ} (hx : n ≤ x) (h : drops n f (shortcutStep x) = false) :
    drops n (f + 1) x = false := by
  simp only [drops, h, Bool.or_false, decide_eq_false_iff_not, not_and, not_lt]
  intro _; exact hx

/-- The fixed prefix: fifteen steps from `4c - 1`, never below it, ending at `M - 1`. -/
theorem prefix_false {c M f : ℕ} (hc : 59049 * c + 17110 = 8192 * M) (hM : M % 8192 = 0)
    (htail : drops (4 * c - 1) f (M - 1) = false) :
    drops (4 * c - 1) (f + 15) (4 * c - 1) = false := by
  have hM1 : 8192 ≤ M := by omega
  apply drops_step (by omega)
  rw [step_odd' (x := 4 * c - 1) (by omega), show (3 * (4 * c - 1) + 1) / 2 = 6 * c - 1 by omega]
  apply drops_step (by omega)
  rw [step_odd' (x := 6 * c - 1) (by omega), show (3 * (6 * c - 1) + 1) / 2 = 9 * c - 1 by omega]
  generalize hv : 9 * c - 1 = v
  have h0 : 59049 * v + 213039 = 73728 * M := by omega
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h1 : 59049 * ((3 * v + 1) / 2) + 290034 = 110592 * M := by omega
  generalize (3 * v + 1) / 2 = v at h1
  apply drops_step (by omega)
  rw [step_even' (x := v) (by omega)]
  have h2 : 59049 * (v / 2) + 145017 = 55296 * M := by omega
  generalize v / 2 = v at h2
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h3 : 59049 * ((3 * v + 1) / 2) + 188001 = 82944 * M := by omega
  generalize (3 * v + 1) / 2 = v at h3
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h4 : 59049 * ((3 * v + 1) / 2) + 252477 = 124416 * M := by omega
  generalize (3 * v + 1) / 2 = v at h4
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h5 : 59049 * ((3 * v + 1) / 2) + 349191 = 186624 * M := by omega
  generalize (3 * v + 1) / 2 = v at h5
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h6 : 59049 * ((3 * v + 1) / 2) + 494262 = 279936 * M := by omega
  generalize (3 * v + 1) / 2 = v at h6
  apply drops_step (by omega)
  rw [step_even' (x := v) (by omega)]
  have h7 : 59049 * (v / 2) + 247131 = 139968 * M := by omega
  generalize v / 2 = v at h7
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h8 : 59049 * ((3 * v + 1) / 2) + 341172 = 209952 * M := by omega
  generalize (3 * v + 1) / 2 = v at h8
  apply drops_step (by omega)
  rw [step_even' (x := v) (by omega)]
  have h9 : 59049 * (v / 2) + 170586 = 104976 * M := by omega
  generalize v / 2 = v at h9
  apply drops_step (by omega)
  rw [step_even' (x := v) (by omega)]
  have h10 : 59049 * (v / 2) + 85293 = 52488 * M := by omega
  generalize v / 2 = v at h10
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h11 : 59049 * ((3 * v + 1) / 2) + 98415 = 78732 * M := by omega
  generalize (3 * v + 1) / 2 = v at h11
  apply drops_step (by omega)
  rw [step_odd' (x := v) (by omega)]
  have h12 : 59049 * ((3 * v + 1) / 2) + 118098 = 118098 * M := by omega
  generalize (3 * v + 1) / 2 = v at h12
  apply drops_step (by omega)
  rw [step_even' (x := v) (by omega)]
  have h13 : 59049 * (v / 2) + 59049 = 59049 * M := by omega
  generalize v / 2 = v at h13
  rw [show v = M - 1 by omega]
  exact htail

/-- The odd tower from `M - 1 = 2^K - 1` never drops below `M - 1`. -/
theorem tail_false {n K f : ℕ} (hn : n ≤ 2 ^ K - 1) (hf : f ≤ K) :
    drops n f (2 ^ K - 1) = false := by
  apply drops_false_of_ge
  intro i hi
  have hiK : i ≤ K := le_trans hi hf
  have e : 2 ^ K = 2 ^ i * 2 ^ (K - i) := by rw [← pow_add, Nat.add_sub_cancel' hiK]
  rw [e, tower i _ (by positivity)]
  have : 2 ^ i * 2 ^ (K - i) ≤ 3 ^ i * 2 ^ (K - i) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
  omega

theorem pow_mod_helper (u : ℕ) : 2 ^ (48 + 162 * (67 + 243 * u)) % 59049 = 17110 := by
  rw [show 48 + 162 * (67 + 243 * u) = 10902 + 39366 * u by ring, pow_add, pow_mul,
    Nat.mul_mod, Nat.pow_mod (2 ^ 39366)]
  norm_num

/-- **The helper is in `S`.** -/
theorem helper_mem_S (t : ℕ) (ht : t % 2187 = 796) :
    S ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 67 + 243 * u := ⟨(t - 67) / 243, by omega⟩
  set K := 35 + 162 * (67 + 243 * u) with hK
  have hpow : 2 ^ (37 + 162 * (67 + 243 * u) + 11) = 8192 * 2 ^ K := by
    rw [hK, show 37 + 162 * (67 + 243 * u) + 11 = 13 + (35 + 162 * (67 + 243 * u)) by ring,
      pow_add]; norm_num
  have hmod := pow_mod_helper u
  rw [show 48 + 162 * (67 + 243 * u) = 37 + 162 * (67 + 243 * u) + 11 by ring, hpow] at hmod
  rw [hpow]
  have hK13 : 13 ≤ K := by omega
  have hM : 2 ^ K % 8192 = 0 := by
    rw [show K = 13 + (K - 13) by omega, pow_add]; simp
  have hM9 : 2 ^ K % 9 = 5 := by
    rw [hK, show 35 + 162 * (67 + 243 * u) = 5 + 6 * (1829 + 6561 * u) by ring, pow_add, pow_mul,
      Nat.mul_mod, Nat.pow_mod (2 ^ 6)]; norm_num
  have hbig : 2 ^ 35 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hbig
  set M := 2 ^ K with hMdef
  set c := (8192 * M - 17110) / 59049 with hcdef
  have hc : 59049 * c + 17110 = 8192 * M := by omega
  have hc144 : c % 144 = 10 := by omega
  have hc154 : 154 ≤ c := by omega
  have hp : parent ⟨615, 576, 154, 144⟩ ((c - 154) / 144) = c := by simp only [parent]; omega
  have hs : source ⟨615, 576, 154, 144⟩ ((c - 154) / 144) = 4 * c - 1 := by
    simp only [source]; omega
  have hlt : 4 * c - 1 < M := by omega
  have hsize : Nat.size (4 * c - 1) ≤ K := Nat.size_le.2 hlt
  have hsize15 : 15 ≤ Nat.size (4 * c - 1) := by
    apply Nat.lt_size.2
    have : 2 ^ 14 ≤ 4 * c - 1 := by omega
    exact le_trans (by norm_num) this
  unfold S
  rw [← hp]
  apply sparse_of_request (List.mem_of_getElem? (show paperRequests[0]? = some ⟨615, 576, 154, 144⟩ from rfl))
    (by decide)
  · rw [hp]; exact hc144
  · rw [hs, show Nat.size (4 * c - 1) = (Nat.size (4 * c - 1) - 15) + 15 by omega]
    apply prefix_false hc hM
    exact tail_false (K := K) (by rw [← hMdef]; omega) (by omega)

#print axioms helper_mem_S
end CollatzConjecture.OneGateHelperSparse
