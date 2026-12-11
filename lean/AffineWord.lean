import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# Affine move words for Collatz equivalences

A move word acts on an affine form `a + b t`. `O` and `H` are forward shortcut steps, and `o` and
`h` are their inverses. `run w (a,b) = some (c,d)` certifies that, for every `t`, the shortcut
orbit relation `P` (with `P n ↔ P (shortcutStep n)`) gives `P (a+b t) ↔ P (c+d t)`. It is checked by
`decide`, so a long chain of steps becomes one kernel computation.
-/

namespace CollatzConjecture.AffineWord

inductive Move | O | H | o | h
  deriving DecidableEq

open Move

def step : Move → ℕ × ℕ → Option (ℕ × ℕ)
  | O, (a, b) => if a % 2 = 1 ∧ b % 2 = 0 then some ((3*a+1)/2, 3*b/2) else none
  | H, (a, b) => if a % 2 = 0 ∧ b % 2 = 0 then some (a/2, b/2) else none
  | o, (a, b) => if 1 ≤ a ∧ (2*a-1) % 3 = 0 ∧ (2*b) % 3 = 0 ∧ ((2*a-1)/3) % 2 = 1 ∧ (2*b/3) % 2 = 0
      then some ((2*a-1)/3, 2*b/3) else none
  | h, (a, b) => some (2*a, 2*b)

def run : List Move → ℕ × ℕ → Option (ℕ × ℕ)
  | [], x => some x
  | m :: w, x => (step m x).bind (run w)

theorem fwdO {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h1 : x % 2 = 1) (h2 : 2*y = 3*x+1) : P x ↔ P y := by
  have e : shortcutStep x = y := by
    rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega
  rw [← e]; exact hp x

theorem fwdH {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h1 : x % 2 = 0) (h2 : 2*y = x) : P x ↔ P y := by
  have e : shortcutStep x = y := by
    rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega
  rw [← e]; exact hp x

theorem step_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : Move)
    (x y : ℕ × ℕ) (hs : step m x = some y) (t : ℕ) :
    P (x.1 + x.2*t) ↔ P (y.1 + y.2*t) := by
  obtain ⟨a, b⟩ := x
  cases m
  · simp only [step] at hs
    split_ifs at hs with hc
    · obtain rfl := Option.some.inj hs
      obtain ⟨c, rfl⟩ : ∃ c, b = 2*c := ⟨b/2, by omega⟩
      dsimp only
      rw [show 3*(2*c)/2 = 3*c by omega, show 2*c*t = 2*(c*t) by ring,
        show 3*c*t = 3*(c*t) by ring]
      exact fwdO hp (by omega) (by omega)
    all_goals simp at hs
  · simp only [step] at hs
    split_ifs at hs with hc
    · obtain rfl := Option.some.inj hs
      obtain ⟨c, rfl⟩ : ∃ c, b = 2*c := ⟨b/2, by omega⟩
      dsimp only
      rw [show 2*c/2 = c by omega, show 2*c*t = 2*(c*t) by ring]
      exact fwdH hp (by omega) (by omega)
    all_goals simp at hs
  · simp only [step] at hs
    split_ifs at hs with hc
    · obtain rfl := Option.some.inj hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      obtain ⟨c, rfl⟩ : ∃ c, b = 3*c := ⟨b/3, by omega⟩
      dsimp only
      rw [show 2*(3*c)/3 = 2*c by omega] at h5 ⊢
      rw [show 3*c*t = 3*(c*t) by ring, show 2*c*t = 2*(c*t) by ring]
      exact (fwdO hp (by omega) (by omega)).symm
    all_goals simp at hs
  · simp only [step] at hs
    obtain rfl := Option.some.inj hs
    dsimp only
    rw [show 2*b*t = 2*(b*t) by ring]
    exact (fwdH hp (by omega) (by omega)).symm

theorem run_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (w : List Move) (x y : ℕ × ℕ), run w x = some y → ∀ t,
      P (x.1 + x.2*t) ↔ P (y.1 + y.2*t)
  | [], x, y, hr, t => by simp only [run, Option.some.injEq] at hr; subst hr; rfl
  | m :: w, x, y, hr, t => by
    simp only [run] at hr
    cases hm : step m x with
    | none => rw [hm] at hr; simp at hr
    | some z =>
      rw [hm] at hr
      exact (step_sound hp m x z hm t).trans (run_sound hp w z y hr t)

open TriplingProfile214 (Q target_iff) in
/-- Two words from the two arms that meet certify `Q` on a whole affine family of parents. -/
theorem q_of_words {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (K M : ℕ)
    (wu wv : List Move)
    (hw : (run wu (5+72*K, 72*M)).isSome = true ∧ run wu (5+72*K, 72*M) = run wv (101+1458*K, 1458*M))
    (t : ℕ) :
    Q P (10+144*(K+M*t)) := by
  rw [target_iff hp, show 5+72*(K+M*t) = (5+72*K) + (72*M)*t by ring,
    show 101+1458*(K+M*t) = (101+1458*K) + (1458*M)*t by ring]
  obtain ⟨hs, he⟩ := hw
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  exact (run_sound hp wu _ z hz t).trans (run_sound hp wv _ z (he ▸ hz) t).symm

/-- Sanity: reproduces `Return214Cylinders.c1239m2048` in one line. -/
theorem sanity {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(3287+2048*t)) :=
  q_of_words hp 3287 2048 [O,H,H,O,O,O,O,H,O,H,H,O,H,H,o] [O,O,H,H,H,H,H,H,H,H,H]
    (by decide) t

end CollatzConjecture.AffineWord

#print axioms CollatzConjecture.AffineWord.sanity
#print axioms CollatzConjecture.AffineWord.q_of_words
