import Mathlib

namespace CollatzConjecture
def shortcutStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2
end CollatzConjecture

/-! # Fixed-clock mergers on whole residue classes of the (2;1,4) parents

For `B = 10 + 144 k`, the arms `B` and `9B - 1` are followed as affine forms `a + b t` on the
progression `k = k₀ + 2^m t` while `b` is even (so every parity is forced). If both arms reach
the same form, `T^[i] B = T^[j] (9B-1)` for every `t`, hence `P B ↔ P (9B-1)` for every
shortcut-invariant `P`, with no induction premise. A table of 123 minimal classes is checked by
`decide`. -/

namespace CollatzConjecture.WholeClassMergers
open CollatzConjecture

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

/-- One step of an affine form `a + b t`, defined only when `b` is even. -/
def stepF (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.2 % 2 = 0 then
    (if p.1 % 2 = 0 then some (p.1 / 2, p.2 / 2) else some ((3 * p.1 + 1) / 2, 3 * p.2 / 2))
  else none

theorem stepF_sound {p q : ℕ × ℕ} (h : stepF p = some q) (t : ℕ) :
    shortcutStep (p.1 + p.2 * t) = q.1 + q.2 * t := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  unfold stepF at h
  simp only at h ⊢
  split_ifs at h with hb ha
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
    rw [show a + 2 * c * t = a + 2 * (c * t) by ring, show 2 * c / 2 = c by omega]
    generalize c * t = X
    rw [step_even (by omega)]; omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
    rw [show a + 2 * c * t = a + 2 * (c * t) by ring, show 3 * (2 * c) / 2 = 3 * c by omega,
      show 3 * c * t = 3 * (c * t) by ring]
    generalize c * t = X
    rw [step_odd (by omega)]; omega

/-- Iterate `stepF`. -/
def runF : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, p => some p
  | n + 1, p => (stepF p).bind (runF n)

theorem runF_sound : ∀ (n : ℕ) {p q : ℕ × ℕ}, runF n p = some q → ∀ t : ℕ,
    shortcutStep^[n] (p.1 + p.2 * t) = q.1 + q.2 * t := by
  intro n
  induction n with
  | zero => intro p q h t; simp only [runF, Option.some.injEq] at h; subst h; rfl
  | succ n ih =>
    intro p q h t
    simp only [runF] at h
    cases hs : stepF p with
    | none => rw [hs] at h; simp at h
    | some r =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      rw [Function.iterate_succ_apply, stepF_sound hs t]
      exact ih h t

/-- The merger test for the class `k ≡ k₀ mod 2^m` at clocks `(i, j)`. -/
def merges (m k₀ i j : ℕ) : Bool :=
  match runF i (10 + 144 * k₀, 144 * 2 ^ m), runF j (9 * (10 + 144 * k₀) - 1, 9 * (144 * 2 ^ m)) with
  | some x, some y => x == y
  | _, _ => false

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- A passed merger test gives the comparison on the whole class. -/
theorem q_of_merges {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m k₀ i j : ℕ}
    (h : merges m k₀ i j = true) (t : ℕ) :
    P (10 + 144 * (k₀ + 2 ^ m * t)) ↔ P (9 * (10 + 144 * (k₀ + 2 ^ m * t)) - 1) := by
  unfold merges at h
  split at h
  · rename_i x y hx hy
    have hxy : x = y := by simpa using h
    subst hxy
    have e1 := runF_sound i hx t
    have e2 := runF_sound j hy t
    simp only at e1 e2
    rw [show 10 + 144 * (k₀ + 2 ^ m * t) = 10 + 144 * k₀ + 144 * 2 ^ m * t by ring,
      show 9 * (10 + 144 * k₀ + 144 * 2 ^ m * t) - 1
        = 9 * (10 + 144 * k₀) - 1 + 9 * (144 * 2 ^ m) * t by
          have : 0 < 9 * (10 + 144 * k₀) := by omega
          rw [Nat.mul_add, show 9 * (144 * 2 ^ m * t) = 9 * (144 * 2 ^ m) * t by ring]; omega,
      iter_label hp i, e1, iter_label hp j (9 * (10 + 144 * k₀) - 1 + 9 * (144 * 2 ^ m) * t), e2]
  · simp at h

/-- The 123 minimal classes `(m, k₀, i, j)`, found by exhaustive search for `m ≤ 16`. -/
def table : List (ℕ × ℕ × ℕ × ℕ) := [(11, 1239, 15, 15), (12, 2775, 16, 16), (13, 1076, 17, 17), (13, 3799, 17, 17), (13, 7639, 17, 17), (14, 343, 18, 18), (14, 1495, 18, 18), (14, 1751, 18, 18), (14, 2740, 18, 18), (14, 3124, 18, 18), (14, 6695, 18, 18), (14, 9016, 18, 18), (14, 13148, 18, 18), (14, 13335, 18, 18), (14, 14719, 18, 18), (14, 14896, 18, 18), (14, 16247, 18, 18), (15, 756, 19, 19), (15, 1655, 19, 19), (15, 2519, 19, 19), (15, 3332, 19, 19), (15, 3959, 19, 19), (15, 4903, 19, 19), (15, 5847, 19, 19), (15, 6383, 19, 19), (15, 6964, 19, 19), (15, 7252, 19, 19), (15, 8599, 19, 19), (15, 9239, 19, 19), (15, 9520, 19, 19), (15, 10367, 19, 19), (15, 10623, 19, 19), (15, 13112, 19, 19), (15, 14935, 19, 19), (15, 15028, 19, 19), (15, 15412, 19, 19), (15, 15728, 19, 19), (15, 17244, 19, 19), (15, 18343, 19, 19), (15, 18983, 19, 19), (15, 18992, 19, 19), (15, 21931, 19, 19), (15, 24839, 19, 19), (15, 25144, 19, 19), (15, 27240, 19, 19), (15, 27927, 19, 19), (15, 28968, 19, 19), (15, 29015, 19, 19), (15, 30167, 19, 19), (15, 31771, 19, 19), (16, 263, 20, 20), (16, 2664, 20, 20), (16, 4392, 20, 20), (16, 4439, 20, 20), (16, 5591, 20, 20), (16, 6007, 20, 20), (16, 6916, 20, 20), (16, 8071, 20, 20), (16, 9052, 20, 20), (16, 10800, 20, 20), (16, 11524, 20, 20), (16, 13183, 20, 20), (16, 13375, 20, 20), (16, 16696, 20, 20), (16, 16791, 20, 20), (16, 16952, 20, 20), (16, 17431, 20, 20), (16, 17588, 20, 20), (16, 18241, 20, 20), (16, 18559, 20, 20), (16, 18815, 20, 20), (16, 19292, 20, 20), (16, 19312, 20, 20), (16, 21040, 20, 20), (16, 23220, 20, 20), (16, 23579, 20, 20), (16, 23604, 20, 20), (16, 23920, 20, 20), (16, 25515, 20, 20), (16, 27095, 20, 20), (16, 27943, 20, 20), (16, 29479, 20, 20), (16, 29940, 20, 20), (16, 30123, 20, 20), (16, 30260, 20, 20), (16, 30772, 20, 20), (16, 31540, 20, 20), (16, 32607, 20, 20), (16, 33456, 20, 20), (16, 35062, 20, 20), (16, 36436, 20, 20), (16, 37688, 20, 20), (16, 37921, 20, 20), (16, 37975, 20, 20), (16, 38518, 20, 20), (16, 39511, 20, 20), (16, 41511, 20, 20), (16, 43235, 20, 20), (16, 44407, 20, 20), (16, 45872, 20, 20), (16, 48448, 20, 20), (16, 50480, 20, 20), (16, 50967, 20, 20), (16, 50984, 20, 20), (16, 51543, 20, 20), (16, 52503, 20, 20), (16, 52735, 20, 20), (16, 52944, 20, 20), (16, 55924, 20, 20), (16, 57655, 20, 20), (16, 58100, 20, 20), (16, 58999, 20, 20), (16, 59303, 20, 20), (16, 59943, 20, 20), (16, 61275, 20, 20), (16, 61303, 20, 20), (16, 63191, 20, 20), (16, 63316, 20, 20), (16, 63727, 20, 20), (16, 64312, 20, 20), (16, 64471, 20, 20), (16, 64535, 20, 20), (16, 64596, 20, 20)]

theorem table_ok : table.all (fun r => merges r.1 r.2.1 r.2.2.1 r.2.2.2) = true := by decide +kernel

/-- **Every listed class merges.** For each `(m, k₀, i, j)` in `table` and every `t`,
`P B ↔ P (9B - 1)` at `B = 10 + 144 (k₀ + 2^m t)`. -/
theorem table_q {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m k₀ i j : ℕ}
    (hr : (m, k₀, i, j) ∈ table) (t : ℕ) :
    P (10 + 144 * (k₀ + 2 ^ m * t)) ↔ P (9 * (10 + 144 * (k₀ + 2 ^ m * t)) - 1) :=
  q_of_merges hp ((List.all_eq_true.mp table_ok) _ hr) t

#print axioms table_q
end CollatzConjecture.WholeClassMergers

/-! # Whole-class mergers for a general tripling row `B = b₀ + s₀ k`

The affine runner of `WholeClassMergers` applies to any progression. If the arms `B` and
`9B - 1` on `k = k₀ + 2^m t` reach the same affine form, then `P B ↔ P (9B - 1)` on the whole
class. Applied here to the (3;0,3) row (and, with two arbitrary arms, to the reduced tied
row (3;3,5)) `B = 91 + 144 k`: the 320 minimal classes of
depth `m ≤ 14`, all meeting at clock `m + 4`. -/

namespace CollatzConjecture.WholeClassMergersRow
open CollatzConjecture WholeClassMergers

/-- The merger test for `B = b₀ + s₀ k` on the class `k ≡ k₀ mod 2^m` at clocks `(i, j)`. -/
def mergesRow (b₀ s₀ m k₀ i j : ℕ) : Bool :=
  match runF i (b₀ + s₀ * k₀, s₀ * 2 ^ m), runF j (9 * (b₀ + s₀ * k₀) - 1, 9 * (s₀ * 2 ^ m)) with
  | some x, some y => x == y
  | _, _ => false

theorem q_of_mergesRow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b₀ s₀ m k₀ i j : ℕ}
    (hb : 0 < b₀) (h : mergesRow b₀ s₀ m k₀ i j = true) (t : ℕ) :
    P (b₀ + s₀ * (k₀ + 2 ^ m * t)) ↔ P (9 * (b₀ + s₀ * (k₀ + 2 ^ m * t)) - 1) := by
  unfold mergesRow at h
  split at h
  · rename_i x y hx hy
    have hxy : x = y := by simpa using h
    subst hxy
    have e1 := runF_sound i hx t
    have e2 := runF_sound j hy t
    simp only at e1 e2
    rw [show b₀ + s₀ * (k₀ + 2 ^ m * t) = b₀ + s₀ * k₀ + s₀ * 2 ^ m * t by ring,
      show 9 * (b₀ + s₀ * k₀ + s₀ * 2 ^ m * t) - 1
        = 9 * (b₀ + s₀ * k₀) - 1 + 9 * (s₀ * 2 ^ m) * t by
          have : 0 < 9 * (b₀ + s₀ * k₀) := by omega
          rw [Nat.mul_add, show 9 * (s₀ * 2 ^ m * t) = 9 * (s₀ * 2 ^ m) * t by ring]; omega,
      iter_label hp i, e1, iter_label hp j (9 * (b₀ + s₀ * k₀) - 1 + 9 * (s₀ * 2 ^ m) * t), e2]
  · simp at h

/-- Row (3;0,3): minimal merging classes `(m, k₀)` with `m ≤ 14`. -/
def table303 : List (ℕ × ℕ) := [(6, 11), (7, 8), (7, 123), (8, 27), (8, 37), (8, 40), (8, 83), (9, 95), (9, 101), (9, 232), (9, 289), (9, 403), (9, 440), (9, 475), (10, 6), (10, 96), (10, 275), (10, 312), (10, 360), (10, 389), (10, 484), (10, 603), (10, 669), (10, 673), (10, 691), (10, 735), (10, 997), (11, 104), (11, 133), (11, 148), (11, 229), (11, 287), (11, 352), (11, 405), (11, 413), (11, 568), (11, 620), (11, 740), (11, 847), (11, 865), (11, 1366), (11, 1371), (11, 1459), (11, 1503), (11, 1528), (11, 1555), (11, 1731), (11, 1798), (11, 1808), (11, 1953), (11, 2029), (12, 108), (12, 228), (12, 241), (12, 262), (12, 272), (12, 363), (12, 493), (12, 517), (12, 599), (12, 616), (12, 856), (12, 868), (12, 925), (12, 969), (12, 1089), (12, 1190), (12, 1377), (12, 1441), (12, 1519), (12, 1765), (12, 1823), (12, 1843), (12, 1853), (12, 1888), (12, 1941), (12, 2015), (12, 2040), (12, 2104), (12, 2182), (12, 2367), (12, 2383), (12, 2420), (12, 2528), (12, 2693), (12, 2708), (12, 2845), (12, 3091), (12, 3267), (12, 3674), (12, 3926), (12, 3931), (12, 4019), (12, 4080), (13, 19), (13, 65), (13, 86), (13, 195), (13, 353), (13, 499), (13, 528), (13, 725), (13, 749), (13, 991), (13, 1016), (13, 1167), (13, 1228), (13, 1343), (13, 1396), (13, 1417), (13, 1541), (13, 1633), (13, 1638), (13, 1669), (13, 1684), (13, 1993), (13, 2051), (13, 2214), (13, 2296), (13, 2301), (13, 2465), (13, 2490), (13, 2650), (13, 2709), (13, 2847), (13, 2867), (13, 2877), (13, 2912), (13, 2964), (13, 2995), (13, 3128), (13, 3151), (13, 3153), (13, 3313), (13, 3688), (13, 4035), (13, 4040), (13, 4524), (13, 4737), (13, 4934), (13, 5228), (13, 5328), (13, 5348), (13, 5408), (13, 5597), (13, 5600), (13, 5803), (13, 5976), (13, 6039), (13, 6108), (13, 6639), (13, 6687), (13, 6885), (13, 6998), (13, 7003), (13, 7061), (13, 7152), (13, 7302), (13, 7322), (13, 7355), (13, 7365), (13, 7430), (13, 7440), (13, 7503), (13, 7531), (13, 7661), (13, 7764), (13, 7767), (13, 7844), (13, 7965), (13, 7985), (13, 8036), (13, 8093), (14, 248), (14, 253), (14, 285), (14, 417), (14, 543), (14, 737), (14, 753), (14, 799), (14, 819), (14, 829), (14, 864), (14, 1111), (14, 1387), (14, 1472), (14, 1517), (14, 1621), (14, 1949), (14, 2053), (14, 2063), (14, 2068), (14, 2084), (14, 2113), (14, 2401), (14, 2505), (14, 2636), (14, 2652), (14, 2773), (14, 2879), (14, 2947), (14, 3180), (14, 3215), (14, 3240), (14, 3379), (14, 3389), (14, 3444), (14, 3717), (14, 3732), (14, 3928), (14, 4099), (14, 4134), (14, 4592), (14, 4837), (14, 4890), (14, 5043), (14, 5201), (14, 5254), (14, 5274), (14, 5332), (14, 5361), (14, 5476), (14, 5541), (14, 5572), (14, 5716), (14, 5900), (14, 6163), (14, 6349), (14, 6488), (14, 6509), (14, 6867), (14, 6893), (14, 6956), (14, 7446), (14, 7645), (14, 7777), (14, 7782), (14, 7814), (14, 7824), (14, 7840), (14, 8087), (14, 8156), (14, 8213), (14, 8251), (14, 8282), (14, 8358), (14, 8655), (14, 9046), (14, 9051), (14, 9067), (14, 9108), (14, 9200), (14, 9272), (14, 9403), (14, 9413), (14, 9478), (14, 9488), (14, 9539), (14, 9592), (14, 9815), (14, 9892), (14, 10084), (14, 10497), (14, 10739), (14, 10881), (14, 10918), (14, 11088), (14, 11231), (14, 11232), (14, 11256), (14, 11317), (14, 11328), (14, 11468), (14, 11472), (14, 11492), (14, 11583), (14, 12100), (14, 12105), (14, 12191), (14, 12206), (14, 12643), (14, 12730), (14, 12783), (14, 12890), (14, 12949), (14, 12989), (14, 13128), (14, 13205), (14, 13391), (14, 13527), (14, 13647), (14, 13745), (14, 13878), (14, 13889), (14, 13928), (14, 14038), (14, 14109), (14, 14129), (14, 14275), (14, 14280), (14, 14422), (14, 14531), (14, 14700), (14, 14747), (14, 14764), (14, 14864), (14, 15174), (14, 15220), (14, 15295), (14, 15343), (14, 15417), (14, 15648), (14, 15753), (14, 15840), (14, 15877), (14, 16043), (14, 16088), (14, 16301), (14, 16329)]

theorem table303_ok :
    table303.all (fun r => mergesRow 91 144 r.1 r.2 (r.1 + 4) (r.1 + 4)) = true := by decide +kernel

/-- **(3;0,3) row.** On every listed class, `P B ↔ P (9B - 1)` for `B = 91 + 144 k`. -/
theorem row303_q {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m k₀ : ℕ}
    (hr : (m, k₀) ∈ table303) (t : ℕ) :
    P (91 + 144 * (k₀ + 2 ^ m * t)) ↔ P (9 * (91 + 144 * (k₀ + 2 ^ m * t)) - 1) :=
  q_of_mergesRow hp (by norm_num) ((List.all_eq_true.mp table303_ok) _ hr) t

#print axioms row303_q

/-- The merger test for two arbitrary arms `a₁ + s₁ k` and `a₂ + s₂ k` on `k ≡ k₀ mod 2^m`. -/
def mergesPair (a₁ s₁ a₂ s₂ m k₀ i j : ℕ) : Bool :=
  match runF i (a₁ + s₁ * k₀, s₁ * 2 ^ m), runF j (a₂ + s₂ * k₀, s₂ * 2 ^ m) with
  | some x, some y => x == y
  | _, _ => false

theorem q_of_mergesPair {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a₁ s₁ a₂ s₂ m k₀ i j : ℕ} (h : mergesPair a₁ s₁ a₂ s₂ m k₀ i j = true) (t : ℕ) :
    P (a₁ + s₁ * (k₀ + 2 ^ m * t)) ↔ P (a₂ + s₂ * (k₀ + 2 ^ m * t)) := by
  unfold mergesPair at h
  split at h
  · rename_i x y hx hy
    have hxy : x = y := by simpa using h
    subst hxy
    have e1 := runF_sound i hx t
    have e2 := runF_sound j hy t
    simp only at e1 e2
    rw [show a₁ + s₁ * (k₀ + 2 ^ m * t) = a₁ + s₁ * k₀ + s₁ * 2 ^ m * t by ring,
      show a₂ + s₂ * (k₀ + 2 ^ m * t) = a₂ + s₂ * k₀ + s₂ * 2 ^ m * t by ring,
      iter_label hp i (a₁ + s₁ * k₀ + s₁ * 2 ^ m * t), e1,
      iter_label hp j (a₂ + s₂ * k₀ + s₂ * 2 ^ m * t), e2]
  · simp at h

/-- Tied row (3;3,5) in its reduced form `35 + 144 k` against `1063 + 4374 k`
(`triplingFiniteUpper_comparison`): minimal merging classes `(m, k₀, i, j)` with `m ≤ 15`. -/
def table335 : List (ℕ × ℕ × ℕ × ℕ) := [(10, 933, 14, 11), (11, 1701, 15, 12), (12, 165, 16, 13), (12, 2085, 16, 13), (12, 3087, 16, 13), (13, 3290, 17, 14), (13, 4111, 17, 14), (13, 4933, 17, 14), (13, 6389, 17, 14), (13, 6629, 17, 14), (13, 7205, 17, 14), (13, 7333, 17, 14), (13, 7595, 17, 14), (14, 2063, 18, 15), (14, 4037, 18, 15), (14, 4186, 18, 15), (14, 4581, 18, 15), (14, 4623, 18, 15), (14, 5157, 18, 15), (14, 5338, 18, 15), (14, 5959, 18, 15), (14, 6779, 18, 15), (14, 7285, 18, 15), (14, 7717, 18, 15), (14, 8437, 18, 15), (14, 9381, 18, 15), (14, 10757, 18, 15), (14, 11077, 18, 15), (14, 13739, 18, 15), (14, 13925, 18, 15), (15, 527, 19, 16), (15, 1047, 19, 16), (15, 2517, 19, 16), (15, 3189, 19, 16), (15, 4029, 19, 16), (15, 4341, 19, 16), (15, 5285, 19, 16), (15, 5925, 19, 16), (15, 5957, 19, 16), (15, 5962, 19, 16), (15, 8619, 19, 16), (15, 8677, 19, 16), (15, 9178, 19, 16), (15, 9253, 19, 16), (15, 9461, 19, 16), (15, 12921, 19, 16), (15, 14853, 19, 16), (15, 15173, 19, 16), (15, 16474, 19, 16), (15, 17626, 19, 16), (15, 17835, 19, 16), (15, 18247, 19, 16), (15, 19343, 19, 16), (15, 20005, 19, 16), (15, 22543, 19, 16), (15, 22746, 19, 16), (15, 25445, 19, 16), (15, 26213, 19, 16), (15, 27259, 19, 16), (15, 28661, 19, 16), (15, 28826, 19, 16), (15, 31941, 19, 16), (15, 32207, 19, 16), (15, 32229, 19, 16), (15, 32527, 19, 16), (15, 32709, 19, 16)]

theorem table335_ok :
    table335.all (fun r => mergesPair 35 144 1063 4374 r.1 r.2.1 r.2.2.1 r.2.2.2) = true := by
  decide +kernel

/-- **Reduced (3;3,5) pair.** On every listed class, `P (35 + 144 k) ↔ P (1063 + 4374 k)`. -/
theorem pair335_q {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m k₀ i j : ℕ}
    (hr : (m, k₀, i, j) ∈ table335) (t : ℕ) :
    P (35 + 144 * (k₀ + 2 ^ m * t)) ↔ P (1063 + 4374 * (k₀ + 2 ^ m * t)) :=
  q_of_mergesPair hp ((List.all_eq_true.mp table335_ok) _ hr) t

#print axioms pair335_q
end CollatzConjecture.WholeClassMergersRow
