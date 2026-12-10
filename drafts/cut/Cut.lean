import Mathlib

/-! # Crossing cut for normalized quarter and upward edges

Indices `j : ℤ`. Short edge `j ~ j+1` only for `j` even. Long edge `j-2 ~ j` only if
`2^j N ≡ 1 mod 3`, read by parity for every integer `j` (`j` even and `N ≡ 1`, or `j` odd and
`N ≡ 2`), and its quarter helper is affordable (`A j`, an arbitrary predicate). Edges are
undirected. Any finite path from 0 to 2 uses `0 ~ 2` (needs `N ≡ 1`, `A 2`) or `1 ~ 3`
(needs `N ≡ 2`, `A 3`). -/

namespace CollatzConjecture.CrossingCut

def good (N : ℕ) (j : ℤ) : Prop := (j % 2 = 0 ∧ N % 3 = 1) ∨ (j % 2 = 1 ∧ N % 3 = 2)

def edge (N : ℕ) (A : ℤ → Prop) (a b : ℤ) : Prop :=
  (b = a + 1 ∧ a % 2 = 0) ∨ (b = a + 2 ∧ good N b ∧ A b)

def adj (N : ℕ) (A : ℤ → Prop) (a b : ℤ) : Prop := edge N A a b ∨ edge N A b a

def Crosses (N : ℕ) (A : ℤ → Prop) : Prop := (N % 3 = 1 ∧ A 2) ∨ (N % 3 = 2 ∧ A 3)

theorem step_cross {N : ℕ} {A : ℤ → Prop} {a b : ℤ} (h : adj N A a b) (ha : a ≤ 1) (hb : 2 ≤ b) :
    Crosses N A := by
  unfold adj edge good at h
  rcases h with (⟨rfl, h2⟩ | ⟨rfl, hg, hA⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · omega
  · have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl
    · rcases hg with ⟨_, hN⟩ | ⟨h, _⟩
      · exact Or.inl ⟨hN, hA⟩
      · norm_num at h
    · rcases hg with ⟨h, _⟩ | ⟨_, hN⟩
      · norm_num at h
      · exact Or.inr ⟨hN, hA⟩
  · omega
  · omega

/-- Every finite path from 0 to 2 crosses through `0 ~ 2` or `1 ~ 3`. -/
theorem crossing_cut {N : ℕ} {A : ℤ → Prop}
    (h : Relation.ReflTransGen (adj N A) 0 2) : Crosses N A := by
  have key : ∀ y, Relation.ReflTransGen (adj N A) 0 y → y ≤ 1 ∨ Crosses N A := by
    intro y hy
    induction hy with
    | refl => left; norm_num
    | tail _ hbc ih =>
      rcases ih with hb | hc
      · rename_i b c _
        by_cases hc : c ≤ 1
        · exact Or.inl hc
        · exact Or.inr (step_cross hbc hb (by omega))
      · exact Or.inr hc
  rcases key 2 h with h' | h'
  · norm_num at h'
  · exact h'

/-- Phase form: with `N ≡ 1` only `0 ~ 2` can carry the path, with `N ≡ 2` only `1 ~ 3`. -/
theorem crossing_cut_one {N : ℕ} {A : ℤ → Prop} (hN : N % 3 = 1)
    (h : Relation.ReflTransGen (adj N A) 0 2) : A 2 := by
  rcases crossing_cut h with ⟨_, h⟩ | ⟨h', _⟩
  · exact h
  · omega

theorem crossing_cut_two {N : ℕ} {A : ℤ → Prop} (hN : N % 3 = 2)
    (h : Relation.ReflTransGen (adj N A) 0 2) : A 3 := by
  rcases crossing_cut h with ⟨h', _⟩ | ⟨_, h⟩
  · omega
  · exact h

#print axioms crossing_cut
#print axioms crossing_cut_one
#print axioms crossing_cut_two
end CollatzConjecture.CrossingCut
