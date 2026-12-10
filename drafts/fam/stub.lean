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
