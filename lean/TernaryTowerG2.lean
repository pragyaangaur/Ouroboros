import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The ternary tower comparison at height 2 is the Collatz conjecture

Anton's comparison (K) reads `P t ↔ P (9 t + 8)` at `t = 3^g w - 1`, that is
`P (3^g w - 1) ↔ P (3^(g+2) w - 1)`. This file proves that its forward half alone,
`P (9 w - 1) → P (81 w - 1)` for every positive `w`, together with shortcut invariance and
`P 1`, gives `P n` for every positive `n`. So for `ReachesOne` it is equivalent to the conjecture.

The proof is a certificate in the style of `TowerJumpLevelThree`. Write `F x = P (x - 1)`. The
shifted indices `x = t + 3` split into arithmetic progressions, and on each one a recorded word of
moves leads to a strictly smaller index at least two. The moves are the two shortcut edges, the free
merge `F x ↔ F (3 x)` at `x ≡ 3 (mod 4)`, and the ternary jump from `9 u` to `81 u`, written `p`.
-/

namespace CollatzConjecture.TernaryTowerG2

open TowerJumpIsCollatz

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

/-- The ternary tower comparison at height 2. -/
def Ternary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (9*u-1) → P (81*u-1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Ternary P)

include hp

private theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

omit hp in
private def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ, ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (F P y → F P (a*t+b))

omit hp in
private theorem splitTwo {a b : ℕ} (h0 : Descent P (2*a) b)
    (h1 : Descent P (2*a) (b+a)) : Descent P a b := by
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with e | o
  · have et : t = 2*(t/2) := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/2)
  · have et : t = 2*(t/2)+1 := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/2)

omit hp in
private theorem splitThree {a b : ℕ} (h0 : Descent P (3*a) b)
    (h1 : Descent P (3*a) (b+a)) (h2 : Descent P (3*a) (b+2*a)) : Descent P a b := by
  intro t
  have rem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases rem with r | r | r
  · have et : t = 3*(t/3) := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/3)
  · have et : t = 3*(t/3)+1 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/3)
  · have et : t = 3*(t/3)+2 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+2*a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h2 (t/3)

private abbrev Aff := ℕ × ℕ

private def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

private def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

omit hp in
private theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

private def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

omit hp in
private theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

private inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | binaryDown

private def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .freeDown
  | 'p' => some .binaryDown
  | _ => none

private def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .freeDown => (x.1/3,x.2/3)
  | .binaryDown => (x.1/9,x.2/9)

private def permitted (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryDown =>
    let u : Aff := (x.1/81,x.2/81)
    decide (0 < u.2) && aligns 81 u 0 1 x && aligns 9 u 0 1 y

include hb in
private theorem permitted_sound {x y : Aff} (m : Move)
    (hm : permitted m x y = true) (t : ℕ) :
    F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0 < p.2) : 0 < atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t = atIndex y t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | freeDown =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex y t = atIndex x t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mp
  | binaryDown =>
    let u : Aff := (x.1/81,x.2/81)
    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨positive,eK⟩ := Bool.and_eq_true_iff.mp ab
    have eqK : 81*atIndex u t = atIndex x t := by simpa using aligns_sound eK t
    have eqH : 9*atIndex u t = atIndex y t := by simpa using aligns_sound eH t
    rw [← eqK, ← eqH]
    exact hb (atIndex u t) (pos u (of_decide_eq_true positive))

private def replay (x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted m x y then replay y w else none

include hb in
private theorem replay_sound (w : List Char) (x z : Aff)
    (hw : replay x w = some z) (t : ℕ) : F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x = z := Option.some.inj hw
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay, e] at hw
    | some m =>
      by_cases ok : permitted m x (next m x) = true
      · have hx : replay (next m x) w = some z := by simpa [replay,e,ok] using hw
        exact fun hz => permitted_sound hp hb m ok t (ih _ hx hz)
      · simp [replay,e,ok] at hw

private def validLeaf (x : Aff) (word : String) : Bool :=
  match replay x word.toList with
  | some y => decide (0 < x.2 ∧ 2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

include hb in
private theorem validLeaf_sound (a b : ℕ) (w : String)
    (v : validLeaf (a,b) w = true) : Descent P a b := by
  cases e : replay (a,b) w.toList with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨_,lo,sl,base⟩ : 0 < b ∧ 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp hb _ _ _ e t⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

private inductive Tree where
  | leaf : String → Tree
  | two : Tree → Tree → Tree
  | three : Tree → Tree → Tree → Tree

private def validTree : Tree → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf (a,b) w
  | .two s t, a, b => validTree s (2*a) b && validTree t (2*a) (b+a)
  | .three r s t, a, b =>
    validTree r (3*a) b && validTree s (3*a) (b+a) && validTree t (3*a) (b+2*a)

include hb in
private theorem validTree_sound (tr : Tree) (a b : ℕ)
    (ht : validTree tr a b = true) : Descent P a b := by
  induction tr generalizing a b with
  | leaf w => exact validLeaf_sound hp hb a b w ht
  | two s t ihs iht =>
    have ⟨hs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    exact splitTwo (ihs _ _ hs) (iht _ _ ht')
  | three r s t ihr ihs iht =>
    have ⟨hrs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    have ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp hrs
    exact splitThree (ihr _ _ hr) (ihs _ _ hs) (iht _ _ ht')

omit hp in
private theorem chain_leaf (a b : ℕ) (z : Aff)
    (fin : decide (0 < b ∧ 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b) = true)
    (imp : ∀ t, F P (atIndex z t) → F P (atIndex (a,b) t)) : Descent P a b := by
  obtain ⟨_,lo,sl,base⟩ := of_decide_eq_true fin
  intro t
  refine ⟨atIndex z t, ?_, ?_, imp t⟩
  · unfold atIndex; omega
  · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base


set_option Elab.async false

private def cert : Tree :=
  (Tree.three (Tree.leaf "b") (Tree.three (Tree.three (Tree.three (Tree.two (Tree.leaf "aJbaJpj") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbap")) (Tree.two (Tree.leaf "aJbaJpj") (Tree.leaf "A"))) (Tree.three (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.leaf "BaJbaJbaJbaJbaJbabaJbaJbaJbaJbaJpjABABBBABABjABjABBBpBBpBBpBBpbbaJbbaJbaJbabaJpjABjABABjABJbbaJpjA"))) (Tree.two (Tree.leaf "aJbaJbbaJbaJbaJpjABABBBBABJbbaJbaJbbaJbapABABABABBBJbbbbaJbaJpjABABjABJbbababaJpjABjABjA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbabaJbaJbaJbaJbaJbaJpjABABBBABABABAJbaJbaJpjbabaJbabaJpjABjABABABBABjABBaJbaJbaJbbaJbbbabaJbaJpjABABBjABABBBBjbbbaJbabaJpjABjABABBBBABJbbaJbaJbbaJbapABABABABBBJbbbbaJbabbbaJpjABBABJbaJbaJbapABABBBABjABJbbabaJbabaJpjABjABABABjABBJbbbabaJpjABjA"))) (Tree.three (Tree.two (Tree.leaf "aJbaJbaJbaJbaJbaJbaJbabaJpjABjABABjABBABaJbaJbababaJpjABjABjABABBBBBjABJbbaJbabababaJpjABjABjABjABA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.leaf "BaJbaJbabbaJbaJbaJbaJbaJpjABABBBABABBjABBJbbbaJbaJbbabapABjABBABBBJpjABBBBpbbabbaJbabaJpjABjABA"))) (Tree.two (Tree.leaf "aJbaJbaJbaJbabaJbaJbaJbaJbaJpjABABBBABABjABjAbabaJpjABjABBBBABJbaJbaJbaJpjABJbbaJbapJpjABjABjAb") (Tree.leaf "A")))) (Tree.three (Tree.three (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbbaJpjABBBJpj")) (Tree.two (Tree.leaf "aJbaJbaJbaJbabaJbaJbaJbaJpjABABBBABjABBBBpBBpBBpaJbaJbaJbbaJbbbaJpjABBABBBBpjABBBBpbbaJbaJbaJbapJpjABjABBBJpj") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.leaf "BaJbaJbaJbbaJbaJbapABABBBBABABJbbaJbabbaJbapJpjABjABjABBp")))) (Tree.three (Tree.two (Tree.leaf "aJbaJbaJbaJbaJbaJbaJbapABABBBABABABABJbbaJbaJpjABABJbbaJbapABABABJbbaJbaJpjbaJbaJpjABABBABJbaJbaJbappJpjABABjABBABaJbaJbabaJbaJbaJbapABABBBABjABBBBpbaJbaJbaJpjABABBBBpbaJbaJbababababaJpjABjABjABjABjA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbabaJbaJbaJbaJbaJpjABABBBABABjABjAbabaJpjA")) (Tree.two (Tree.leaf "aJbaJbaJbaJbabaJpjABjABABjABBABaJbaJbababaJpjABjABjA") (Tree.leaf "A"))) (Tree.three (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.leaf "BaJbaJbabaJbaJbabaJpjABjABABjABBBjABBaJbaJbaJbbababaJbaJpjABABBABjABBABBJbbbaJbababbaJpjABBBBpABABaJbaJbabaJpjABjABABjABj"))) (Tree.two (Tree.two (Tree.two (Tree.two (Tree.leaf "BBj") (Tree.two (Tree.leaf "BBABaJbaJbababaJpjABjABj") (Tree.leaf "BBABA"))) (Tree.leaf "aJbabaJbaJpjABABBABBBBpb")) (Tree.leaf "BA")) (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BaJbaJbaJbbbaJbaJpjABABjABBBjABBaJbaJbabaJbaJbbaJbabaJpjABjABABBABjABBJbbbaJbbaJpjABBBjABABaJbaJbabapABjABABjABj") (Tree.leaf "BA"))))) (Tree.three (Tree.three (Tree.two (Tree.leaf "aJbaJbaJbaJbapABABaJbaJbabaJpjABjABABjABABABaJbaJbaJbaJbaJbaJpjABABBBABJbbaJbabababbaJpjABBBBpABjABABABBJbbbaJbaJbbbaJbaJpjABABAJbaJbaJpjABABBBBABABaJbaJbabaJpjABjABJbbababaJpjABjABjABBBp") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbaJbaJbaJpjABABBBABJbaJbaJbaJpjABABBBJbbbbaJbappABjABABJbaJbaJbaJbbaJbaJbaJpjABABBBBABABABJbbaJbaJpbbababaJpjABjABjABBBpjABBABj")) (Tree.two (Tree.leaf "aJbabaJpjA") (Tree.leaf "A"))) (Tree.three (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbaJbaJbaJbbaJbaJbaJpjABABBBBABABABABJbbaJbaJpjABABJbbaJbapABABABJbbaJbaJbbbbapABBjABBABJbaJbaJbapABABBBJbbbbaJbaJbbbapABBABBjABjABJbbapJpjABBABABaJbaJbabaJpjABjABABj")) (Tree.two (Tree.leaf "aJbaJbaJbaJbabaJbaJbaJbaJbaJbaJpjABABBBABABABjABBBjbbaJpjABBBBpbbaJbbbaJpjABBABBBABJbbaJbababaJpjABjABjABJpj") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbabaJbaJbaJbaJbaJbaJbaJpjABABBBABABABABjABjapjbabaJpjABj"))) (Tree.three (Tree.two (Tree.leaf "aJbabaJbaJbaJbaJpjABABBBABAJbaJbaJbbbabaJbaJpjABABBjABABBjbaJbabaJpjABjABABABABaJbaJbabaJbbaJbaJbaJpjABABBBBABjABBBBpbaJbaJbaJpjABABBBBpbaJbaJbabababaJpjABjABjABjABABj") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BaJbaJbaJpjABABaJbaJbaJbaJbaJbapJpjABjABBBJpjABABj") (Tree.leaf "BA"))) (Tree.two (Tree.leaf "aJbaJbbaJbaJpjABABABJbbaJbaJpjABABABj") (Tree.leaf "A"))))) (Tree.three (Tree.leaf "abb") (Tree.three (Tree.three (Tree.two (Tree.two (Tree.leaf "aJbaJbaJbaJbaJbaJbaJpjABABBBABABABJbbaJbaJpjbaJbabapABjABABABBABJbaJbaJbappABjABBBABaJbaJbaJbbaJbapABABABABBJbbbaJbabbbapABBJbbaJbaJbaJpjABABBBBABjABBJbbbaJbbababaJpjABjABjABBBpABj") (Tree.leaf "BA")) (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbaJbabaJpjABjABABj")) (Tree.two (Tree.leaf "aJbaJbaJbaJbaJbaJbapABABBBABABABJbbaJbaJpjbaJbabaJpjABjABABABBABJbaJbaJbappJpjABABj") (Tree.leaf "A"))) (Tree.three (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbaJbaJbaJbaJbaJbbaJbaJbaJpjABABBBBABABABABABABJbbaJbaJpbbaJbapABABABABJbbaJbabbbaJpjABBABABABABJbbaJbaJpjbaJbbapJpjABBABABBABJbaJbaJbapJpjABjABBBJbbbbaJpjABBj")) (Tree.leaf "abaJbaJpjA") (Tree.two (Tree.leaf "A") (Tree.leaf "aJbaJbaJbabaJbaJbaJbaJbaJbaJbaJpjABABBBABABABABjABjapjbabaJpjABjABjAb"))) (Tree.three (Tree.two (Tree.leaf "aJbbaJpj") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.two (Tree.leaf "BBaJbaJbaJbbaJbaJbaJbapABABBBABBBBpBBpbbabaJpjABjABBBBpb") (Tree.leaf "aJbaJbaJbabaJbaJbaJbaJpjABABBBABjABBBBBBBJbbbbbbbbabaJbabaJpjABjABABABABBJbbbaJbapABABjABBBABaJbaJbaJbbaJbapABABABABBJbbbaJbaJpjABABAJbaJbaJpjbapABjABj")))) (Tree.two (Tree.two (Tree.leaf "BaJbaJbabaJbbaJbaJbaJbaJpjABABBBABBBBpBJpjbabaJpjABjABj") (Tree.leaf "BA")) (Tree.leaf "A")))) (Tree.three (Tree.three (Tree.leaf "ababbb") (Tree.two (Tree.leaf "aJbaJbaJbapABABaJbaJbabaJpjABjABABjA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BA") (Tree.leaf "BaJbaJbabapABjA")))) (Tree.three (Tree.two (Tree.leaf "aJbaJbaJbabaJbaJbaJbaJbaJbaJpjABABBBABABABjABBBjbbaJpjABBBBpbbaJbbbaJpjABBABBBJbbbaJbaJbapABABaJbaJbabaJpjABjABABjABjA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.two (Tree.leaf "BaJbaJbaJbbaJbabaJpjABjABABBABjABBaJbaJbaJbbabbaJbaJpjABABABBBBpbbaJpjABBBjA") (Tree.leaf "BA"))) (Tree.two (Tree.leaf "aJbaJbaJbaJbbaJbaJbaJpjABABBBBABABABJbbaJbaJpbbababaJpjABjABjABBBpjA") (Tree.leaf "A"))) (Tree.three (Tree.two (Tree.leaf "A") (Tree.leaf "abaJbaJbaJbaJpjABABBBJbaJbaJbabaJbapABABBABBJbbaJbaJbapJpjABjABBBBBBjABJbbaJbababababaJpjABjABjABjABjABA")) (Tree.two (Tree.leaf "aJbaJbaJbaJbaJbaJbabaJbaJbaJbaJbaJpjABABBBABABjABjABBBpBBpBBpBBpbbaJbbaJbaJbabaJpjABjABABjABABBBJbaJbaJbabaJbaJpjABABBJbbbaJbaJpjABABAJbaJbapABABaJbaJbabaJpjABjABABjABjABjA") (Tree.leaf "A")) (Tree.two (Tree.leaf "A") (Tree.leaf "aJbbaJbaJpjABA"))))))

omit hp in
private theorem cert_ok : validTree cert 1 3 = true := by decide +kernel

include hb in
private theorem root_sound : Descent P 1 3 := validTree_sound hp hb cert 1 3 cert_ok

include hb in
/-- **Height 2 suffices.** A shortcut-invariant label with `P 1` and the ternary comparison at height 2
holds at every positive integer. -/
theorem label_of_ternary (h1 : P 1) : ∀ n, 0 < n → P n := by
  have D := root_sound hp hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with small | big
    · have : n = 1 := by omega
      subst this; exact h1
    · obtain ⟨y, y2, ylt, imp⟩ := D (n-2)
      have ex : 1*(n-2)+3 = n+1 := by omega
      rw [ex] at ylt imp
      have hy : P (y-1) := ih (y-1) (by omega) (by omega)
      have := imp hy
      simpa [F] using this

omit hp in
private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

omit hp in
/-- The Collatz conjecture is equivalent to the ternary tower comparison at height 2. -/
theorem collatz_iff_ternary :
    (∀ n, 0 < n → ReachesOne n) ↔ Ternary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_ternary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

#print axioms label_of_ternary
#print axioms collatz_iff_ternary

end CollatzConjecture.TernaryTowerG2
