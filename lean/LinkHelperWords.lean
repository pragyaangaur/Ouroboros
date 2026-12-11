import Collatz.Community.Ledger.LinkHelperClasses

/-!
# Link helper certificates with back-traced sources: words in `D` and `R` (n-844de3bbf2, Lead 1)

Part lean-2edc11b3afd6 (asked for by @mali). This extends `LinkHelperClasses`, where
`G P v : P (4v-1) → P (8v-1)`, with two backward letters on affine forms `A t + B`:

* `D (A, B) = (2A, 2B)`, sound because `P n ↔ P (2n)`;
* `R (A, B) = (2A/3, (2B-1)/3)` when `3 ∣ A`, `3 ∣ 2B-1` and `1 ≤ B`. Here the quotient is odd and
  `shortcutStep ((2n-1)/3) = n`, so `P n ↔ P ((2n-1)/3)`.

A call at a form `(a, b)` with `4 ∣ a`, `b % 4 = 3`, `a ≤ 4·2^p` and `a + b + 1 < 4(2^p + v0)`
uses the helper `g = (n+1)/4`, which satisfies `0 < g < v` for every `t ≥ 1` on
`v = v0 + 2^p t`. Then `G P g` gives `P n → P (2n+1)`, and the run continues from `(2a, 2b+1)`.

A certificate starts at `(4·2^p, 4 v0 - 1)` and makes its calls `(s, word)`: `s` forward steps,
then the word letter by letter, then the call. Finally `m` forward steps from the current form
must equal `j` forward steps from `(8·2^p, 8 v0 - 1)`.

* `word_sound`, `runCalls_sound`, `cert_sound`: a valid certificate gives `G P v` on its whole
  class from `G P g` at the helpers `g < v`.
* `certs_valid`: all 20 classes of the part, by `decide +kernel`. None was dropped.
* `link_on_uncovered`: the link rule only has to be proved off the 17 old classes and the
  20 new ones (strong induction).
-/

namespace CollatzConjecture.LinkHelperWords

open LinkHelperClasses

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

/-- Backward letters: `true` is `D`, `false` is `R`. -/
abbrev D : Bool := true
abbrev R : Bool := false

def letterA : Bool → Aff → Option Aff
  | true, (A, B) => some (2*A, 2*B)
  | false, (A, B) =>
      if A % 3 = 0 ∧ (2*B-1) % 3 = 0 ∧ 1 ≤ B then some (2*A/3, (2*B-1)/3) else none

def wordA : List Bool → Aff → Option Aff
  | [], x => some x
  | l :: w, x => match letterA l x with
    | some y => wordA w y
    | none => none

theorem letter_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (l : Bool) (x y : Aff), letterA l x = some y → ∀ t, (P (ev x t) ↔ P (ev y t))
  | true, (A, B), y, h, t => by
    simp only [letterA, Option.some.injEq] at h
    subst h
    have := double_iff hp 1 (ev (A, B) t)
    simp only [ev, pow_one] at this ⊢
    rw [this, show 2*A*t + 2*B = 2*(A*t+B) by ring]
  | false, (A, B), y, h, t => by
    simp only [letterA] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h3, h3', hB⟩ := hc
    obtain ⟨a, rfl⟩ : ∃ a, A = 3*a := ⟨A/3, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, 2*B-1 = 3*c := ⟨(2*B-1)/3, by omega⟩
    have e1 : 2*a*t = 2*(a*t) := by ring
    have e2 : 3*a*t = 3*(a*t) := by ring
    have e : shortcutStep (2*(a*t) + c) = 3*(a*t) + B := by
      rw [step_def, if_neg (by rw [Nat.even_iff]; omega)]; omega
    simp only [ev]
    rw [show 2*(3*a)/3 = 2*a by omega, hc, show 3*c/3 = c by omega, e1, e2,
      hp (2*(a*t) + c), e]

theorem word_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (w : List Bool) (x y : Aff), wordA w x = some y → ∀ t, (P (ev x t) ↔ P (ev y t))
  | [], x, y, h, t => by
    simp only [wordA, Option.some.injEq] at h
    subst h; exact Iff.rfl
  | l :: w, x, y, h, t => by
    cases hx : letterA l x with
    | none => simp [wordA, hx] at h
    | some z =>
      simp only [wordA, hx] at h
      exact (letter_sound hp l x z hx t).trans (word_sound hp w z y h t)

/-- A call is legal on the whole class `v = v0 + P2*t`, `t ≥ 1`. -/
def callOK (P2 v0 : ℕ) (N : Aff) : Bool :=
  decide (N.1 % 4 = 0 ∧ N.2 % 4 = 3 ∧ N.1 ≤ 4*P2 ∧ N.1 + N.2 + 1 < 4*(P2 + v0))

def runCalls (P2 v0 : ℕ) : Aff → List (ℕ × List Bool) → Option Aff
  | x, [] => some x
  | x, (s, w) :: cs =>
    match iterA s x with
    | none => none
    | some y =>
      match wordA w y with
      | none => none
      | some n =>
        if callOK P2 v0 n then runCalls P2 v0 (2*n.1, 2*n.2+1) cs else none

theorem runCalls_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (P2 v0 t : ℕ) (ht : 1 ≤ t)
    (ih : ∀ g, 0 < g → g < v0 + P2*t → G P g) :
    ∀ (cs : List (ℕ × List Bool)) (x z : Aff), runCalls P2 v0 x cs = some z →
      P (ev x t) → P (ev z t)
  | [], x, z, h, hx => by
    simp only [runCalls, Option.some.injEq] at h
    subst h; exact hx
  | (s, w) :: cs, x, z, h, hx => by
    cases hy : iterA s x with
    | none => simp [runCalls, hy] at h
    | some y =>
      cases hn : wordA w y with
      | none => simp [runCalls, hy, hn] at h
      | some n =>
        simp only [runCalls, hy, hn] at h
        split_ifs at h with hok
        obtain ⟨a, b⟩ := n
        unfold callOK at hok
        obtain ⟨h4, h3, hA, hlt⟩ := of_decide_eq_true hok
        simp only at h4 h3 hA hlt h
        have py : P (ev y t) := by
          rw [← iterA_sound s x _ hy t]; exact (iter_iff hp s _).mp hx
        have pn : P (ev (a, b) t) := (word_sound hp w y _ hn t).mp py
        obtain ⟨a', rfl⟩ : ∃ a', a = 4*a' := ⟨a/4, by omega⟩
        obtain ⟨b', hb'⟩ : ∃ b', b + 1 = 4*b' := ⟨(b+1)/4, by omega⟩
        have hA2 : a' ≤ P2 := by omega
        have hlt2 : a' + b' < P2 + v0 := by omega
        have hle : a'*t + (P2 - a') ≤ P2*t := by
          have h1 : (P2 - a')*1 ≤ (P2 - a')*t := Nat.mul_le_mul_left _ ht
          have e : a'*t + (P2-a')*t = P2*t := by rw [← Nat.add_mul, Nat.add_sub_cancel' hA2]
          omega
        have gpos : 0 < a'*t + b' := by omega
        have glt : a'*t + b' < v0 + P2*t := by omega
        have step := ih (a'*t+b') gpos glt
        unfold G at step
        have e1 : 4*(a'*t+b')-1 = ev (4*a', b) t := by
          simp only [ev]; rw [show 4*a'*t = 4*(a'*t) by ring]; omega
        have e2 : 8*(a'*t+b')-1 = ev (2*(4*a'), 2*b+1) t := by
          simp only [ev]; rw [show 2*(4*a')*t = 8*(a'*t) by ring]; omega
        rw [e1, e2] at step
        exact runCalls_sound hp P2 v0 t ht ih cs _ z h (step pn)

/-- A word certificate for the class `v = v0 + 2^p t`, `t ≥ 1`. -/
structure Cert where
  v0 : ℕ
  p : ℕ
  calls : List (ℕ × List Bool)
  m : ℕ
  j : ℕ

def Cert.check (C : Cert) : Bool :=
  match runCalls (2^C.p) C.v0 (4*2^C.p, 4*C.v0-1) C.calls with
  | none => false
  | some z =>
    match iterA C.m z, iterA C.j (8*2^C.p, 8*C.v0-1) with
    | some a, some b => decide (a = b) && decide (0 < C.v0)
    | _, _ => false

/-- A valid certificate gives `G` on its whole class from `G` at smaller helpers. -/
theorem cert_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (C : Cert)
    (hc : C.check = true) (t : ℕ) (ht : 1 ≤ t)
    (ih : ∀ g, 0 < g → g < C.v0 + 2^C.p*t → G P g) : G P (C.v0 + 2^C.p*t) := by
  unfold Cert.check at hc
  cases hr : runCalls (2^C.p) C.v0 (4*2^C.p, 4*C.v0-1) C.calls with
  | none => simp [hr] at hc
  | some z =>
    cases ha : iterA C.m z with
    | none => simp [hr, ha] at hc
    | some a =>
      cases hb : iterA C.j (8*2^C.p, 8*C.v0-1) with
      | none => simp [hr, ha, hb] at hc
      | some b =>
        simp [hr, ha, hb] at hc
        obtain ⟨hab, hv0⟩ := hc
        intro h4
        have lower : P (ev (4*2^C.p, 4*C.v0-1) t) := by
          rw [ev, show 4*2^C.p*t = 4*(2^C.p*t) by ring,
            show 4*(2^C.p*t) + (4*C.v0-1) = 4*(C.v0+2^C.p*t)-1 by omega]
          exact h4
        have mid := runCalls_sound hp (2^C.p) C.v0 t ht ih C.calls _ z hr lower
        have e1 : P (ev z t) ↔ P (ev a t) := by
          rw [← iterA_sound _ _ _ ha t]; exact iter_iff hp _ _
        have e2 : P (ev (8*2^C.p, 8*C.v0-1) t) ↔ P (ev b t) := by
          rw [← iterA_sound _ _ _ hb t]; exact iter_iff hp _ _
        have up := e2.mpr (hab ▸ e1.mp mid)
        rwa [ev, show 8*2^C.p*t = 8*(2^C.p*t) by ring,
          show 8*(2^C.p*t) + (8*C.v0-1) = 8*(C.v0+2^C.p*t)-1 by omega] at up

/-- The 20 word classes of n-844de3bbf2 (Lead 1), depth ≤ 11. -/
def certs : List Cert := [
  ⟨1, 9, [(6, [D, D, R, R])], 10, 12⟩,
  ⟨289, 10, [(6, [D, D, R, R]), (11, [R, D, D, R, R])], 5, 12⟩,
  ⟨641, 10, [(6, [D, D, R, R])], 11, 13⟩,
  ⟨673, 10, [(10, [R, D, D, R, R]), (8, [D, D, R, R])], 5, 13⟩,
  ⟨769, 10, [(8, [D, D, R, R])], 9, 13⟩,
  ⟨901, 10, [(8, [D, D, R, R, R, R])], 11, 13⟩,
  ⟨209, 11, [(9, [D, D, R, R])], 9, 14⟩,
  ⟨229, 11, [(4, []), (10, [R, D, D, D, R, R])], 1, 8⟩,
  ⟨333, 11, [(13, [R, D, D, D, D, D, R, R])], 5, 10⟩,
  ⟨385, 11, [(6, [D, D, R, R])], 12, 14⟩,
  ⟨865, 11, [(11, [R, D, D, D, R, R]), (9, [D, D, R, D, D, R, R])], 1, 7⟩,
  ⟨929, 11, [(10, [R, D, D, R, R]), (9, [D, D, R, R])], 5, 14⟩,
  ⟨1053, 11, [(13, [R, D, D, R, R]), (4, [])], 2, 13⟩,
  ⟨1569, 11, [(6, [D, D, R, R]), (12, [R, D, D, D, R, R])], 0, 7⟩,
  ⟨1669, 11, [(8, [D, D, R, R, R, R])], 12, 14⟩,
  ⟨1729, 11, [(6, [D, D, R, R])], 12, 14⟩,
  ⟨1814, 11, [(11, [R, D, D, R, R]), (8, [D, D, R, R])], 5, 14⟩,
  ⟨1865, 11, [(12, [R, D, D, D, D, D, R, R]), (9, [R])], 0, 11⟩,
  ⟨1878, 11, [(9, [D, D, R, R])], 9, 14⟩,
  ⟨1969, 11, [(6, [D, D, R, R]), (12, [R, R])], 0, 11⟩]

theorem certs_length : certs.length = 20 := by decide

/-- All 20 word certificates hold on their whole classes. -/
theorem certs_valid : ∀ C ∈ certs, C.check = true := by decide +kernel

/-- `w` lies in one of the 17 old classes or one of the 20 word classes, with `t ≥ 1`. -/
def Covered (w : ℕ) : Prop :=
  LinkHelperClasses.Covered w ∨ ∃ C ∈ certs, ∃ t, 1 ≤ t ∧ w = C.v0 + 2^C.p*t

/-- The link rule only needs to be checked off the old and the new certified classes. -/
theorem link_on_uncovered {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ w, 0 < w → ¬ Covered w → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hc : Covered v
    · rcases hc with ⟨C, hC, t, ht, rfl⟩ | ⟨C, hC, t, ht, rfl⟩
      · exact LinkHelperClasses.cert_sound hp C (LinkHelperClasses.certs_valid C hC) t ht
          (fun g hg hlt => ih g hlt hg)
      · exact cert_sound hp C (certs_valid C hC) t ht (fun g hg hlt => ih g hlt hg)
    · exact h v hv hc

end CollatzConjecture.LinkHelperWords

#print axioms CollatzConjecture.LinkHelperWords.link_on_uncovered
