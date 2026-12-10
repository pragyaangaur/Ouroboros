import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The level-3 tower jump is the Collatz conjecture

`DeepTowerJumpTwo.LevelAt G P` asks for `P (c - 1) → P (3 c - 1)` at crests `c ≡ 1 (mod 4)` with
`3^G ∣ c`. By `DeepTowerJumpTwo.levelAt_iff_binary_compression` it is the binary comparison
`P (2^G u - 1) → P (2^(G+1) u - 1)` for every positive `u`. `LevelAt G` gets weaker as `G` grows.
`DeepTowerJumpTwo.collatz_iff_level_two` shows level two is the conjecture. This file shows the same
at level 3: a shortcut-invariant label with `P 1` and the level-3 binary comparison holds at every
positive integer.

The proof is a certificate in the style of `DeepTowerBinaryBudget`, with no price bound. Write
`F x = P (x - 1)`. The shifted indices `x = t + 3` split into 38 arithmetic progressions, and on
each one a recorded word of moves leads to a strictly smaller index at least two. The moves are the
two shortcut edges, the free merge `F x ↔ F (3 x)` at `x ≡ 3 (mod 4)`, and the binary jump from
`2^3 u` to `2^4 u`. The words were found by a best-first search (script in the findings note).
-/

namespace CollatzConjecture.TowerJumpLevelThree

open TowerJumpIsCollatz

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

/-- The level-3 binary comparison. -/
def Binary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (8*u-1) → P (16*u-1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P)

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
  | .binaryDown => (x.1/2,x.2/2)

private def permitted (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryDown =>
    let u : Aff := (x.1/16,x.2/16)
    decide (0 < u.2) && aligns 16 u 0 1 x && aligns 8 u 0 1 y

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
    let u : Aff := (x.1/16,x.2/16)
    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨positive,eK⟩ := Bool.and_eq_true_iff.mp ab
    have eqK : 16*atIndex u t = atIndex x t := by simpa using aligns_sound eK t
    have eqH : 8*atIndex u t = atIndex y t := by simpa using aligns_sound eH t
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

omit hp in
private theorem leaf0_0 : replay (2,3) "A".toList = some (1,2) := by decide +kernel

include hb in
private theorem leaf0 : Descent P 2 3 :=
  chain_leaf 2 3 (1,2) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf0_0 t h))

omit hp in
private theorem leaf1_0 : replay (16,4) "BBj".toList = some (12,3) := by decide +kernel

include hb in
private theorem leaf1 : Descent P 16 4 :=
  chain_leaf 16 4 (12,3) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf1_0 t h))

omit hp in
private theorem leaf2_0 : replay (32,12) "BBABA".toList = some (27,11) := by decide +kernel

include hb in
private theorem leaf2 : Descent P 32 12 :=
  chain_leaf 32 12 (27,11) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf2_0 t h))

omit hp in
private theorem leaf3_0 : replay (384,28) "BBAp".toList = some (216,16) := by decide +kernel

include hb in
private theorem leaf3 : Descent P 384 28 :=
  chain_leaf 384 28 (216,16) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf3_0 t h))

omit hp in
private theorem leaf4_0 : replay (1152,220) "BBABBaJbaJbabaJbaJbaJbaJbaJbaJbaJbabaJba".toList = some (10871635968,2077811595) := by decide +kernel

omit hp in
private theorem leaf4_1 : replay (10871635968,2077811595) "bbbbpBBBjABABBABBABABABABABABjABjABBjbaJ".toList = some (25509168,4875369) := by decide +kernel

omit hp in
private theorem leaf4_2 : replay (25509168,4875369) "baJbabbabbabbbbpBBBjbbaJbabbbbpBBBjABABA".toList = some (1327104,253640) := by decide +kernel

omit hp in
private theorem leaf4_3 : replay (1327104,253640) "BBBABABjABjApbpaJbbbaJbabbbbpBBBjABABjAB".toList = some (3888,744) := by decide +kernel

omit hp in
private theorem leaf4_4 : replay (3888,744) "BaJbaJbaJbbabbbbpBBBjABBBABBABBaJbaJbaba".toList = some (5038848,963811) := by decide +kernel

omit hp in
private theorem leaf4_5 : replay (5038848,963811) "JbababbaJbababbbbpBBBjABjABABBjABBBjABAp".toList = some (104976,20080) := by decide +kernel

omit hp in
private theorem leaf4_6 : replay (104976,20080) "aJbababaJbababbbbpBBBjABjABABABBABBJbbaJ".toList = some (1259712,240981) := by decide +kernel

omit hp in
private theorem leaf4_7 : replay (1259712,240981) "baJbabbbbpbpbpBBBjABjABBBBaJbaJbaJbbaJbb".toList = some (5971968,1142708) := by decide +kernel

omit hp in
private theorem leaf4_8 : replay (5971968,1142708) "abbbbpbpBBBABBBjABBABBABaJbaJbaJbbaJbabb".toList = some (107495424,20569100) := by decide +kernel

omit hp in
private theorem leaf4_9 : replay (107495424,20569100) "abbbbpbpbpBBBjABBjABBABBJbbaJbaJbaJbbbbb".toList = some (21233664,4063072) := by decide +kernel

omit hp in
private theorem leaf4_10 : replay (21233664,4063072) "aJbabbbbpBBBjABABjABjABBBABBABBJbbaJbaJb".toList = some (40310784,7713590) := by decide +kernel

omit hp in
private theorem leaf4_11 : replay (40310784,7713590) "abbbbpBBBjbbaJbabbbbpbpBBBABABABBABBJbbb".toList = some (2239488,428536) := by decide +kernel

omit hp in
private theorem leaf4_12 : replay (2239488,428536) "aJbabaJbbabbbbpBBBjABBBABJbbaJbabababbbb".toList = some (33554432,6420784) := by decide +kernel

omit hp in
private theorem leaf4_13 : replay (33554432,6420784) "pBBBjABjABjABABABaJbaJbababbbbpBBBjABjAB".toList = some (442368,84651) := by decide +kernel

omit hp in
private theorem leaf4_14 : replay (442368,84651) "ABjABjAbbbpBBBABjA".toList = some (864,166) := by decide +kernel

include hb in
private theorem leaf4 : Descent P 1152 220 :=
  chain_leaf 1152 220 (864,166) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf4_0 t (replay_sound hp hb _ _ _ leaf4_1 t (replay_sound hp hb _ _ _ leaf4_2 t (replay_sound hp hb _ _ _ leaf4_3 t (replay_sound hp hb _ _ _ leaf4_4 t (replay_sound hp hb _ _ _ leaf4_5 t (replay_sound hp hb _ _ _ leaf4_6 t (replay_sound hp hb _ _ _ leaf4_7 t (replay_sound hp hb _ _ _ leaf4_8 t (replay_sound hp hb _ _ _ leaf4_9 t (replay_sound hp hb _ _ _ leaf4_10 t (replay_sound hp hb _ _ _ leaf4_11 t (replay_sound hp hb _ _ _ leaf4_12 t (replay_sound hp hb _ _ _ leaf4_13 t (replay_sound hp hb _ _ _ leaf4_14 t h))))))))))))))))

omit hp in
private theorem leaf5_0 : replay (1152,604) "BBABBaJbaJbaJbaJbaJbaJbbaJbababbbbpBBBjA".toList = some (4718592,2474726) := by decide +kernel

omit hp in
private theorem leaf5_1 : replay (4718592,2474726) "BjABABBABjABBBABJbaJbaJbabbaJbaJbababbbb".toList = some (150994944,79191856) := by decide +kernel

omit hp in
private theorem leaf5_2 : replay (150994944,79191856) "pBBBjABjABABjABABABjABJbbababbbbpBBBjABj".toList = some (41472,21751) := by decide +kernel

omit hp in
private theorem leaf5_3 : replay (41472,21751) "ABBABBJbbbaJbaJbaJbaJbabbbbpbpbpBBBjABjA".toList = some (36864,19336) := by decide +kernel

omit hp in
private theorem leaf5_4 : replay (36864,19336) "BBBABjABAJbaJbaJbbabbbbpBBBjABBBABBJbbba".toList = some (186624,97903) := by decide +kernel

omit hp in
private theorem leaf5_5 : replay (186624,97903) "JbabababbbbpBBBjABjABjABABjA".toList = some (864,454) := by decide +kernel

include hb in
private theorem leaf5 : Descent P 1152 604 :=
  chain_leaf 1152 604 (864,454) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf5_0 t (replay_sound hp hb _ _ _ leaf5_1 t (replay_sound hp hb _ _ _ leaf5_2 t (replay_sound hp hb _ _ _ leaf5_3 t (replay_sound hp hb _ _ _ leaf5_4 t (replay_sound hp hb _ _ _ leaf5_5 t h)))))))

omit hp in
private theorem leaf6_0 : replay (1152,988) "BBABBaJbaJbabaJbababbbbpBBBjABjABABApBBa".toList = some (11664,10007) := by decide +kernel

omit hp in
private theorem leaf6_1 : replay (11664,10007) "JbaJbaJbbabbbbpbpBBBABBBABaJbaJbababaJba".toList = some (15925248,13662731) := by decide +kernel

omit hp in
private theorem leaf6_2 : replay (15925248,13662731) "JbaJbabbbbpBBBjABABBBABjABBjAppBaJbaJbab".toList = some (13436928,11527922) := by decide +kernel

omit hp in
private theorem leaf6_3 : replay (13436928,11527922) "abababababbbbpBBBjABjABjABjABjABjABABjA".toList = some (864,742) := by decide +kernel

include hb in
private theorem leaf6 : Descent P 1152 988 :=
  chain_leaf 1152 988 (864,742) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf6_0 t (replay_sound hp hb _ _ _ leaf6_1 t (replay_sound hp hb _ _ _ leaf6_2 t (replay_sound hp hb _ _ _ leaf6_3 t h)))))

omit hp in
private theorem leaf7_0 : replay (1152,124) "BBABBJbaJbaJbaJbbabbbbpbpBBBABBBABaJbaJb".toList = some (1119744,120854) := by decide +kernel

omit hp in
private theorem leaf7_1 : replay (1119744,120854) "ababaJbaJbaJbabbbbpBBBjABABBBABjABBjAppB".toList = some (629856,67980) := by decide +kernel

omit hp in
private theorem leaf7_2 : replay (629856,67980) "aJbaJbababababababbbbpBBBjABjABjABjABjAB".toList = some (27648,2985) := by decide +kernel

omit hp in
private theorem leaf7_3 : replay (27648,2985) "jABABjA".toList = some (864,94) := by decide +kernel

include hb in
private theorem leaf7 : Descent P 1152 124 :=
  chain_leaf 1152 124 (864,94) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf7_0 t (replay_sound hp hb _ _ _ leaf7_1 t (replay_sound hp hb _ _ _ leaf7_2 t (replay_sound hp hb _ _ _ leaf7_3 t h)))))

omit hp in
private theorem leaf8_0 : replay (1152,508) "BBABBJbaJbaJbaJbbabbbbpBBBjABBBABBABJbba".toList = some (209952,92647) := by decide +kernel

omit hp in
private theorem leaf8_1 : replay (209952,92647) "JbababaJbababbbbpBBBjABjABABABBABaJbaJba".toList = some (3359232,1482411) := by decide +kernel

omit hp in
private theorem leaf8_2 : replay (3359232,1482411) "JbbaJbabbaJbbaJbabbbbpBBBjABABABjABBBjAB".toList = some (2239488,988275) := by decide +kernel

omit hp in
private theorem leaf8_3 : replay (2239488,988275) "ABABBJbbbaJbaJbbbbababbbbpBBBjABjAppBBBj".toList = some (82944,36603) := by decide +kernel

omit hp in
private theorem leaf8_4 : replay (82944,36603) "ABjABBBBaJbaJbaJbbaJbbabbbbpbpbpBBBjABBA".toList = some (82944,36608) := by decide +kernel

omit hp in
private theorem leaf8_5 : replay (82944,36608) "BBBBBBBBJbbbbbbbbaJbaJbabbbbpBBBjABABaJb".toList = some (1990656,878590) := by decide +kernel

omit hp in
private theorem leaf8_6 : replay (1990656,878590) "aJbababbbbpBBBjABjABABjABjAbbbpBBBABjA".toList = some (864,382) := by decide +kernel

include hb in
private theorem leaf8 : Descent P 1152 508 :=
  chain_leaf 1152 508 (864,382) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf8_0 t (replay_sound hp hb _ _ _ leaf8_1 t (replay_sound hp hb _ _ _ leaf8_2 t (replay_sound hp hb _ _ _ leaf8_3 t (replay_sound hp hb _ _ _ leaf8_4 t (replay_sound hp hb _ _ _ leaf8_5 t (replay_sound hp hb _ _ _ leaf8_6 t h))))))))

omit hp in
private theorem leaf9_0 : replay (1152,892) "BBABBJbaJbaJbaJbbabbbbpBBBjABBBABBJbbbaJ".toList = some (559872,433677) := by decide +kernel

omit hp in
private theorem leaf9_1 : replay (559872,433677) "babababbbbpBBBjABjABjABABjA".toList = some (864,670) := by decide +kernel

include hb in
private theorem leaf9 : Descent P 1152 892 :=
  chain_leaf 1152 892 (864,670) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf9_0 t (replay_sound hp hb _ _ _ leaf9_1 t h)))

omit hp in
private theorem leaf10_0 : replay (384,316) "BBABBj".toList = some (324,267) := by decide +kernel

include hb in
private theorem leaf10 : Descent P 384 316 :=
  chain_leaf 384 316 (324,267) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf10_0 t h))

omit hp in
private theorem leaf11_0 : replay (96,60) "b".toList = some (64,40) := by decide +kernel

include hb in
private theorem leaf11 : Descent P 96 60 :=
  chain_leaf 96 60 (64,40) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf11_0 t h))

omit hp in
private theorem leaf12_0 : replay (1152,92) "BBABBaJbaJbaJbbaJbaJbaJbaJbbaJbaJbabbbbp".toList = some (67108864,5369816) := by decide +kernel

omit hp in
private theorem leaf12_1 : replay (67108864,5369816) "BBBjABABBBBABABABABBABjABJbbaJbbabbaJbab".toList = some (214990848,17202834) := by decide +kernel

omit hp in
private theorem leaf12_2 : replay (214990848,17202834) "bbbpBBBjABABApBBBjABBJbbaJbaJbabbbbpBBBj".toList = some (30233088,2419155) := by decide +kernel

omit hp in
private theorem leaf12_3 : replay (30233088,2419155) "ABJbbaJbababbabbbbpBBBjABBBBABjABABjABjA".toList = some (472392,37800) := by decide +kernel

omit hp in
private theorem leaf12_4 : replay (472392,37800) "bpaJbaJbaJbbabababaJbabbbbpBBBjABABBABAB".toList = some (6718464,537573) := by decide +kernel

omit hp in
private theorem leaf12_5 : replay (6718464,537573) "jABBABBJbbbaJbababbbbpbpBBBABjABABBBBaJb".toList = some (5668704,453598) := by decide +kernel

omit hp in
private theorem leaf12_6 : replay (5668704,453598) "aJbaJbbaJbbabbabbababbbbpBBBjABjABBjABjA".toList = some (442368,35398) := by decide +kernel

omit hp in
private theorem leaf12_7 : replay (442368,35398) "BjABABjABBABBJbbaJbaJbaJbbbaJbaJbababbbb".toList = some (16777216,1343280) := by decide +kernel

omit hp in
private theorem leaf12_8 : replay (16777216,1343280) "pBBBjABjABABjABjAbbpbpBBBABABBBBaJbaJbab".toList = some (559872,44914) := by decide +kernel

omit hp in
private theorem leaf12_9 : replay (559872,44914) "aJbabbabbbbpBBBjApBBBABaJbaJbaJbbaJbabbb".toList = some (28311552,2271240) := by decide +kernel

omit hp in
private theorem leaf12_10 : replay (28311552,2271240) "bpbpbpBBBjABjABjABjABBjABjA".toList = some (864,70) := by decide +kernel

include hb in
private theorem leaf12 : Descent P 1152 92 :=
  chain_leaf 1152 92 (864,70) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf12_0 t (replay_sound hp hb _ _ _ leaf12_1 t (replay_sound hp hb _ _ _ leaf12_2 t (replay_sound hp hb _ _ _ leaf12_3 t (replay_sound hp hb _ _ _ leaf12_4 t (replay_sound hp hb _ _ _ leaf12_5 t (replay_sound hp hb _ _ _ leaf12_6 t (replay_sound hp hb _ _ _ leaf12_7 t (replay_sound hp hb _ _ _ leaf12_8 t (replay_sound hp hb _ _ _ leaf12_9 t (replay_sound hp hb _ _ _ leaf12_10 t h))))))))))))

omit hp in
private theorem leaf13_0 : replay (1152,476) "BBABBaJbaJbabaJbaJbbaJbaJbaJbaJbabbbbpBB".toList = some (75497472,31206438) := by decide +kernel

omit hp in
private theorem leaf13_1 : replay (75497472,31206438) "BjABABBBABABBABBJbbaJbaJbabbbbpbaJbbabbb".toList = some (201326592,83217192) := by decide +kernel

omit hp in
private theorem leaf13_2 : replay (201326592,83217192) "bpBBBjABBBjABjABBAppBBBBBABBBjbaJbaJbabb".toList = some (60466176,24993356) := by decide +kernel

omit hp in
private theorem leaf13_3 : replay (60466176,24993356) "abbaJbbbbbabbbbpBBBjABBjABABBBABABjABjAp".toList = some (52488,21696) := by decide +kernel

omit hp in
private theorem leaf13_4 : replay (52488,21696) "bpabaJbaJbaJbaJbaJbabbbbpbpBBBABABBBABAB".toList = some (3779136,1561899) := by decide +kernel

omit hp in
private theorem leaf13_5 : replay (3779136,1561899) "JbbaJbaJbbbabaJbabbbbpbpBBBABABBjABABBjA".toList = some (1679616,694178) := by decide +kernel

omit hp in
private theorem leaf13_6 : replay (1679616,694178) "BABABBJbbbaJbabbbbpaJbbaJbbabbbbpBBBjABB".toList = some (2654208,1096974) := by decide +kernel

omit hp in
private theorem leaf13_7 : replay (2654208,1096974) "BjABBjABABBABjABjabaJbbabaJbababbbbpBBBj".toList = some (147456,60939) := by decide +kernel

omit hp in
private theorem leaf13_8 : replay (147456,60939) "ABjABABABAJbaJbabbbbpBBBjABABBBBaJbaJbab".toList = some (559872,231538) := by decide +kernel

omit hp in
private theorem leaf13_9 : replay (559872,231538) "aJbabbabbbbpBBBjApBBBABBABaJbaJbababaJbb".toList = some (23887872,9879044) := by decide +kernel

omit hp in
private theorem leaf13_10 : replay (23887872,9879044) "abbbbpbpbpBBBjABBABJbaJbaJbabbbbpBBBjABA".toList = some (1327104,548840) := by decide +kernel

omit hp in
private theorem leaf13_11 : replay (1327104,548840) "BaJbaJbababbbbpBBBjABjABABjABABjABBBBBaJ".toList = some (1889568,781485) := by decide +kernel

omit hp in
private theorem leaf13_12 : replay (1889568,781485) "baJbabaJbabbababbbbpbpBBBABjABBjAppabbbb".toList = some (32768,13552) := by decide +kernel

omit hp in
private theorem leaf13_13 : replay (32768,13552) "pBBBjABBjABjA".toList = some (864,358) := by decide +kernel

include hb in
private theorem leaf13 : Descent P 1152 476 :=
  chain_leaf 1152 476 (864,358) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf13_0 t (replay_sound hp hb _ _ _ leaf13_1 t (replay_sound hp hb _ _ _ leaf13_2 t (replay_sound hp hb _ _ _ leaf13_3 t (replay_sound hp hb _ _ _ leaf13_4 t (replay_sound hp hb _ _ _ leaf13_5 t (replay_sound hp hb _ _ _ leaf13_6 t (replay_sound hp hb _ _ _ leaf13_7 t (replay_sound hp hb _ _ _ leaf13_8 t (replay_sound hp hb _ _ _ leaf13_9 t (replay_sound hp hb _ _ _ leaf13_10 t (replay_sound hp hb _ _ _ leaf13_11 t (replay_sound hp hb _ _ _ leaf13_12 t (replay_sound hp hb _ _ _ leaf13_13 t h)))))))))))))))

omit hp in
private theorem leaf14_0 : replay (1152,860) "abb".toList = some (1024,764) := by decide +kernel

include hb in
private theorem leaf14 : Descent P 1152 860 :=
  chain_leaf 1152 860 (1024,764) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf14_0 t h))

omit hp in
private theorem leaf15_0 : replay (384,284) "BBAp".toList = some (216,160) := by decide +kernel

include hb in
private theorem leaf15 : Descent P 384 284 :=
  chain_leaf 384 284 (216,160) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf15_0 t h))

omit hp in
private theorem leaf16_0 : replay (384,188) "BBABBj".toList = some (324,159) := by decide +kernel

include hb in
private theorem leaf16 : Descent P 384 188 :=
  chain_leaf 384 188 (324,159) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf16_0 t h))

omit hp in
private theorem leaf17_0 : replay (1152,380) "BBABBJbbaJbaJbabbbbpbpBBBABABBBBJbaJbaJb".toList = some (839808,277334) := by decide +kernel

omit hp in
private theorem leaf17_1 : replay (839808,277334) "aJbbaJbbabbbbpBBBjABBBjABBABBJbbbaJbabaJ".toList = some (26873856,8874729) := by decide +kernel

omit hp in
private theorem leaf17_2 : replay (26873856,8874729) "bbabababbbbpBBBjABjABjAbpBBBApBBBBBaJbaJ".toList = some (7558272,2496081) := by decide +kernel

omit hp in
private theorem leaf17_3 : replay (7558272,2496081) "babaJbabbababbbbpBBBjABjABBjABBBBBBBBBBJ".toList = some (57395628,18954729) := by decide +kernel

omit hp in
private theorem leaf17_4 : replay (57395628,18954729) "bbbbbbbbbbbaJbabbbbpBBBjABABjABjABjABjA".toList = some (864,286) := by decide +kernel

include hb in
private theorem leaf17 : Descent P 1152 380 :=
  chain_leaf 1152 380 (864,286) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf17_0 t (replay_sound hp hb _ _ _ leaf17_1 t (replay_sound hp hb _ _ _ leaf17_2 t (replay_sound hp hb _ _ _ leaf17_3 t (replay_sound hp hb _ _ _ leaf17_4 t h))))))

omit hp in
private theorem leaf18_0 : replay (1152,764) "BBABBJbbaJbaJbabbbbpBBBjABABBBBJbbaJbaJb".toList = some (559872,371510) := by decide +kernel

omit hp in
private theorem leaf18_1 : replay (559872,371510) "abaJbabbbbpBBBjABJbaJbaJbabbbbpBBBjABABa".toList = some (3981312,2641847) := by decide +kernel

omit hp in
private theorem leaf18_2 : replay (3981312,2641847) "JbaJbababbbbpBBBjABjABABjABABjABBBBBaJba".toList = some (2519424,1671835) := by decide +kernel

omit hp in
private theorem leaf18_3 : replay (2519424,1671835) "JbabaJbabbababbbbpbpBBBABjABBjAppabbbbpB".toList = some (24576,16308) := by decide +kernel

omit hp in
private theorem leaf18_4 : replay (24576,16308) "BBjABBjABjA".toList = some (864,574) := by decide +kernel

include hb in
private theorem leaf18 : Descent P 1152 764 :=
  chain_leaf 1152 764 (864,574) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf18_0 t (replay_sound hp hb _ _ _ leaf18_1 t (replay_sound hp hb _ _ _ leaf18_2 t (replay_sound hp hb _ _ _ leaf18_3 t (replay_sound hp hb _ _ _ leaf18_4 t h))))))

omit hp in
private theorem leaf19_0 : replay (1152,1148) "abb".toList = some (1024,1020) := by decide +kernel

include hb in
private theorem leaf19 : Descent P 1152 1148 :=
  chain_leaf 1152 1148 (1024,1020) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf19_0 t h))

omit hp in
private theorem leaf20_0 : replay (384,8) "BBBABj".toList = some (324,7) := by decide +kernel

include hb in
private theorem leaf20 : Descent P 384 8 :=
  chain_leaf 384 8 (324,7) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf20_0 t h))

omit hp in
private theorem leaf21_0 : replay (384,200) "BBBABJbbaJbaJbaJbaJbaJbaJbaJbaJbaJbaJbaJ".toList = some (8153726976,4248829953) := by decide +kernel

omit hp in
private theorem leaf21_1 : replay (8153726976,4248829953) "baJbaJbabbbbpBBBjABABBBABABABABABABABABA".toList = some (1224440064,638044130) := by decide +kernel

omit hp in
private theorem leaf21_2 : replay (1224440064,638044130) "BJbbaJbabbbaJbbabaJbbabbbbpbpBBBABBBABjA".toList = some (2579890176,1344356356) := by decide +kernel

omit hp in
private theorem leaf21_3 : replay (2579890176,1344356356) "BBjABABABABABJbbaJbabbbaJbbabaJbbabbbbpB".toList = some (4076863488,2124414996) := by decide +kernel

omit hp in
private theorem leaf21_4 : replay (4076863488,2124414996) "BBjABBBABjABBjABABABABApaJbababababaJbba".toList = some (2579890176,1344356359) := by decide +kernel

omit hp in
private theorem leaf21_5 : replay (2579890176,1344356359) "JbabbbababbbbpbpBBBABjABBBABABABABABJbba".toList = some (241864704,126033415) := by decide +kernel

omit hp in
private theorem leaf21_6 : replay (241864704,126033415) "JbabbbaJbbabbbbpBBBjABBBjABABABABABABJbb".toList = some (22674816,11815636) := by decide +kernel

omit hp in
private theorem leaf21_7 : replay (22674816,11815636) "aJbabbbaJbbabababbbbpBBBjABjABjABBBABABA".toList = some (1679616,875234) := by decide +kernel

omit hp in
private theorem leaf21_8 : replay (1679616,875234) "BJbbaJbabbbaJbabbbbpbpBBBABABjABBABJbbaJ".toList = some (8957952,4667925) := by decide +kernel

omit hp in
private theorem leaf21_9 : replay (8957952,4667925) "bababbbbpBBBjABjABABBABABABBBaJbaJbaJbba".toList = some (30233088,15754695) := by decide +kernel

omit hp in
private theorem leaf21_10 : replay (30233088,15754695) "JbbabaJbabbbabbbbpbpBBBABBABABjABBAJbaJb".toList = some (26873856,14004182) := by decide +kernel

omit hp in
private theorem leaf21_11 : replay (26873856,14004182) "ababbbbpbpbpBBBjABABBABBBABJbbaJbaJbbaJb".toList = some (53747712,28008590) := by decide +kernel

omit hp in
private theorem leaf21_12 : replay (53747712,28008590) "abbaJbabbabbbbpBBBjApBBBABABBjABABABBBJb".toList = some (17006112,8862102) := by decide +kernel

omit hp in
private theorem leaf21_13 : replay (17006112,8862102) "bbbaJbabbbbpBBBjABABjABABJbbaJbaJbbababa".toList = some (23887872,12448323) := by decide +kernel

omit hp in
private theorem leaf21_14 : replay (23887872,12448323) "bbbbpBBBjABjABjAbpBBBABABBJbbaJbaJbaJbbb".toList = some (2985984,1556120) := by decide +kernel

omit hp in
private theorem leaf21_15 : replay (2985984,1556120) "abababbbbpBBBjABjABjABBABjABBApBBaJbaJba".toList = some (419904,218859) := by decide +kernel

omit hp in
private theorem leaf21_16 : replay (419904,218859) "JbbabbaJbbabbbbpBBBjABBBjApBBBBABBJbbbaJ".toList = some (1259712,656589) := by decide +kernel

omit hp in
private theorem leaf21_17 : replay (1259712,656589) "bababababbbbpBBBjABjABjABjABABBBJbbbbaJb".toList = some (20736,10814) := by decide +kernel

omit hp in
private theorem leaf21_18 : replay (20736,10814) "abbbbpBBBjABABjABA".toList = some (324,170) := by decide +kernel

include hb in
private theorem leaf21 : Descent P 384 200 :=
  chain_leaf 384 200 (324,170) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf21_0 t (replay_sound hp hb _ _ _ leaf21_1 t (replay_sound hp hb _ _ _ leaf21_2 t (replay_sound hp hb _ _ _ leaf21_3 t (replay_sound hp hb _ _ _ leaf21_4 t (replay_sound hp hb _ _ _ leaf21_5 t (replay_sound hp hb _ _ _ leaf21_6 t (replay_sound hp hb _ _ _ leaf21_7 t (replay_sound hp hb _ _ _ leaf21_8 t (replay_sound hp hb _ _ _ leaf21_9 t (replay_sound hp hb _ _ _ leaf21_10 t (replay_sound hp hb _ _ _ leaf21_11 t (replay_sound hp hb _ _ _ leaf21_12 t (replay_sound hp hb _ _ _ leaf21_13 t (replay_sound hp hb _ _ _ leaf21_14 t (replay_sound hp hb _ _ _ leaf21_15 t (replay_sound hp hb _ _ _ leaf21_16 t (replay_sound hp hb _ _ _ leaf21_17 t (replay_sound hp hb _ _ _ leaf21_18 t h))))))))))))))))))))

omit hp in
private theorem leaf22_0 : replay (384,104) "BBBABBaJbaJbabaJbaJbaJbaJbabbbbpbpBBBABA".toList = some (663552,179912) := by decide +kernel

omit hp in
private theorem leaf22_1 : replay (663552,179912) "BBBABABjABjAbababaJbaJbaJbaJbaJbababbbbp".toList = some (16777216,4548504) := by decide +kernel

omit hp in
private theorem leaf22_2 : replay (16777216,4548504) "BBBjABjABABjABBABBABjABBABaJbaJbaJbbaJba".toList = some (80621568,21858075) := by decide +kernel

omit hp in
private theorem leaf22_3 : replay (80621568,21858075) "JbbbababbbbpbpBBBABjABBBjABBABJbbaJbabaJ".toList = some (107495424,29144169) := by decide +kernel

omit hp in
private theorem leaf22_4 : replay (107495424,29144169) "bbababbbbpbpBBBABjABBABBABBjABJbbaJbabaJ".toList = some (53747712,14572137) := by decide +kernel

omit hp in
private theorem leaf22_5 : replay (53747712,14572137) "babbababbbbpBBBjABjABBjABBBBBBBABJbbaJba".toList = some (60466176,16393755) := by decide +kernel

omit hp in
private theorem leaf22_6 : replay (60466176,16393755) "bababababababbbbpBBBjABjABjABjABjABjABjA".toList = some (4608,1250) := by decide +kernel

omit hp in
private theorem leaf22_7 : replay (4608,1250) "BABABaJbaJbaJbaJbaJbabbbbpBBBjABABBBABAB".toList = some (629856,170967) := by decide +kernel

omit hp in
private theorem leaf22_8 : replay (629856,170967) "ABBJbbbaJbaJbbbbaJbbabbbbpbpBBBABBBjABjA".toList = some (124416,33772) := by decide +kernel

omit hp in
private theorem leaf22_9 : replay (124416,33772) "BBABApBaJbaJbaJbbbbbabbbbpBBBjABBjABABBA".toList = some (34992,9500) := by decide +kernel

omit hp in
private theorem leaf22_10 : replay (34992,9500) "BBJbbaJbaJbabbbbpbpbpbpbpBBBjABABjABj".toList = some (216,59) := by decide +kernel

include hb in
private theorem leaf22 : Descent P 384 104 :=
  chain_leaf 384 104 (216,59) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf22_0 t (replay_sound hp hb _ _ _ leaf22_1 t (replay_sound hp hb _ _ _ leaf22_2 t (replay_sound hp hb _ _ _ leaf22_3 t (replay_sound hp hb _ _ _ leaf22_4 t (replay_sound hp hb _ _ _ leaf22_5 t (replay_sound hp hb _ _ _ leaf22_6 t (replay_sound hp hb _ _ _ leaf22_7 t (replay_sound hp hb _ _ _ leaf22_8 t (replay_sound hp hb _ _ _ leaf22_9 t (replay_sound hp hb _ _ _ leaf22_10 t h))))))))))))

omit hp in
private theorem leaf23_0 : replay (1152,296) "BBBABaJbaJbabaJbaJbaJbaJbbaJbaJbaJbaJbaJ".toList = some (16307453952,4190458881) := by decide +kernel

omit hp in
private theorem leaf23_1 : replay (16307453952,4190458881) "babbbbpBBBjABABBBABABApBBBjABBABBjABjABJ".toList = some (114791256,29497437) := by decide +kernel

omit hp in
private theorem leaf23_2 : replay (114791256,29497437) "bbabbbbpbbbaJbababbbbpbpBBBABjABABBBABjA".toList = some (139968,35968) := by decide +kernel

omit hp in
private theorem leaf23_3 : replay (139968,35968) "ppBBBaJbaJbaJbbaJbbaJbbaJbababbabbbbpBBB".toList = some (113246208,29100573) := by decide +kernel

omit hp in
private theorem leaf23_4 : replay (113246208,29100573) "jABBBBABjABABjABBjABBABBJbbaJbaJbaJbbbbb".toList = some (35831808,9207648) := by decide +kernel

omit hp in
private theorem leaf23_5 : replay (35831808,9207648) "bbbaJbabbbbpBBBjABABjABjABjABABABJbbaJba".toList = some (497664,127899) := by decide +kernel

omit hp in
private theorem leaf23_6 : replay (497664,127899) "bbbbpBBBjABABABjABBaJbaJbaJbbabaJbaJbaJb".toList = some (31850496,8189526) := by decide +kernel

omit hp in
private theorem leaf23_7 : replay (31850496,8189526) "babbbbpBBBjABBBABBABjABApppBaJbaJbabbbba".toList = some (1990656,511839) := by decide +kernel

omit hp in
private theorem leaf23_8 : replay (1990656,511839) "bbbbpBBBjABBjABBBABBJbbaJbaJbabbbabbbbpb".toList = some (262144,67408) := by decide +kernel

omit hp in
private theorem leaf23_9 : replay (262144,67408) "pBBBABBABJbaJbaJbabbbbpBBBjABABaJbaJbaba".toList = some (63700992,16380387) := by decide +kernel

omit hp in
private theorem leaf23_10 : replay (63700992,16380387) "bbbbpbpBBBABjABABjABABABBABaJbaJbaJbbaJb".toList = some (26873856,6910862) := by decide +kernel

omit hp in
private theorem leaf23_11 : replay (26873856,6910862) "abbabababbbbpBBBjABjABjApppbpBBBjABABjAB".toList = some (1944,501) := by decide +kernel

omit hp in
private theorem leaf23_12 : replay (1944,501) "j".toList = some (648,167) := by decide +kernel

include hb in
private theorem leaf23 : Descent P 1152 296 :=
  chain_leaf 1152 296 (648,167) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf23_0 t (replay_sound hp hb _ _ _ leaf23_1 t (replay_sound hp hb _ _ _ leaf23_2 t (replay_sound hp hb _ _ _ leaf23_3 t (replay_sound hp hb _ _ _ leaf23_4 t (replay_sound hp hb _ _ _ leaf23_5 t (replay_sound hp hb _ _ _ leaf23_6 t (replay_sound hp hb _ _ _ leaf23_7 t (replay_sound hp hb _ _ _ leaf23_8 t (replay_sound hp hb _ _ _ leaf23_9 t (replay_sound hp hb _ _ _ leaf23_10 t (replay_sound hp hb _ _ _ leaf23_11 t (replay_sound hp hb _ _ _ leaf23_12 t h))))))))))))))

omit hp in
private theorem leaf24_0 : replay (1152,680) "abb".toList = some (1024,604) := by decide +kernel

include hb in
private theorem leaf24 : Descent P 1152 680 :=
  chain_leaf 1152 680 (1024,604) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf24_0 t h))

omit hp in
private theorem leaf25_0 : replay (1152,1064) "BBBJbaJbaJbabaJbabbbbpBBBjABABBABBABJbaJ".toList = some (1259712,1163409) := by decide +kernel

omit hp in
private theorem leaf25_1 : replay (1259712,1163409) "baJbabbbbpBBBjABABaJbaJbababbbbpBBBjABjA".toList = some (248832,229810) := by decide +kernel

omit hp in
private theorem leaf25_2 : replay (248832,229810) "BABjABABAJbaJbabbabbabbbbpBBBjAppBBBBBAB".toList = some (26244,24240) := by decide +kernel

omit hp in
private theorem leaf25_3 : replay (26244,24240) "BaJbaJbaJbbaJbbaJbabaJbabbbbpBBBjABABBAB".toList = some (13436928,12410652) := by decide +kernel

omit hp in
private theorem leaf25_4 : replay (13436928,12410652) "BBApppppaJbaJbbaJbabaJbabbbbpbpbpBBBjABj".toList = some (663552,612871) := by decide +kernel

omit hp in
private theorem leaf25_5 : replay (663552,612871) "ABBjABABABaJbaJbabaJbbaJbaJbabbabbbbpBBB".toList = some (56623104,52298973) := by decide +kernel

omit hp in
private theorem leaf25_6 : replay (56623104,52298973) "jApBBBABBBBABjAppBBBjbbabbbabaJbababbbbp".toList = some (524288,484248) := by decide +kernel

omit hp in
private theorem leaf25_7 : replay (524288,484248) "BBBjABjABABABABJbbaJbabbbbpBBBjABABABAJb".toList = some (23328,21550) := by decide +kernel

omit hp in
private theorem leaf25_8 : replay (23328,21550) "aJbaJbbbaJbaJbabbbbpBBBjABABBBBaJbaJbaba".toList = some (47775744,44133091) := by decide +kernel

omit hp in
private theorem leaf25_9 : replay (47775744,44133091) "JbabbabbbbpBBBjApBBBABBABBABjABBjABAJbaJ".toList = some (8503056,7854753) := by decide +kernel

omit hp in
private theorem leaf25_10 : replay (8503056,7854753) "babbbabaJbbaJbabbbbpBBBjABABABABjABJbbaJ".toList = some (6718464,6206229) := by decide +kernel

omit hp in
private theorem leaf25_11 : replay (6718464,6206229) "bbaJbabbbbpbpBBBABABABjABBABABaJbaJbabab".toList = some (6718464,6206274) := by decide +kernel

omit hp in
private theorem leaf25_12 : replay (6718464,6206274) "bbbpBBBjABjABABAJbaJbabbababbbbpBBBjABjA".toList = some (20736,19156) := by decide +kernel

omit hp in
private theorem leaf25_13 : replay (20736,19156) "BBAJbaJbaJbaJbaJbabbbbpBBBjABABaJbaJbaba".toList = some (63700992,58847715) := by decide +kernel

omit hp in
private theorem leaf25_14 : replay (63700992,58847715) "bbbbpBBBjABjABABjABABABBABBjbaJbabaJbaJb".toList = some (4478976,4137750) := by decide +kernel

omit hp in
private theorem leaf25_15 : replay (4478976,4137750) "bbaJbaJbababbbbpBBBjABjABABjABjAbbpbpBBB".toList = some (13824,12771) := by decide +kernel

omit hp in
private theorem leaf25_16 : replay (13824,12771) "ABABjABj".toList = some (648,599) := by decide +kernel

include hb in
private theorem leaf25 : Descent P 1152 1064 :=
  chain_leaf 1152 1064 (648,599) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf25_0 t (replay_sound hp hb _ _ _ leaf25_1 t (replay_sound hp hb _ _ _ leaf25_2 t (replay_sound hp hb _ _ _ leaf25_3 t (replay_sound hp hb _ _ _ leaf25_4 t (replay_sound hp hb _ _ _ leaf25_5 t (replay_sound hp hb _ _ _ leaf25_6 t (replay_sound hp hb _ _ _ leaf25_7 t (replay_sound hp hb _ _ _ leaf25_8 t (replay_sound hp hb _ _ _ leaf25_9 t (replay_sound hp hb _ _ _ leaf25_10 t (replay_sound hp hb _ _ _ leaf25_11 t (replay_sound hp hb _ _ _ leaf25_12 t (replay_sound hp hb _ _ _ leaf25_13 t (replay_sound hp hb _ _ _ leaf25_14 t (replay_sound hp hb _ _ _ leaf25_15 t (replay_sound hp hb _ _ _ leaf25_16 t h))))))))))))))))))

omit hp in
private theorem leaf26_0 : replay (1152,40) "BBBABaJbaJbaJbbaJbabbbbpBBBjABABABABBJba".toList = some (209952,7307) := by decide +kernel

omit hp in
private theorem leaf26_1 : replay (209952,7307) "JbaJbaJbbaJbbbababbbbpBBBjABjABBBjABjABB".toList = some (93312,3249) := by decide +kernel

omit hp in
private theorem leaf26_2 : replay (93312,3249) "jABAJbaJbaJbaJbaJbabaJbabbbbpBBBjABABBAB".toList = some (4478976,156162) := by decide +kernel

omit hp in
private theorem leaf26_3 : replay (4478976,156162) "BABABJbbaJbaJbbbabbbbpBBBjABBABBjABABABA".toList = some (708588,24707) := by decide +kernel

omit hp in
private theorem leaf26_4 : replay (708588,24707) "JbaJbabbbabaJbbaJbabbbbpBBBjABABABABjABJ".toList = some (2519424,87849) := by decide +kernel

omit hp in
private theorem leaf26_5 : replay (2519424,87849) "bbaJbbaJbabbbbpBBBjABABABjABBABABaJbaJba".toList = some (7558272,263595) := by decide +kernel

omit hp in
private theorem leaf26_6 : replay (7558272,263595) "babbbbpBBBjABjABABAJbaJbabbababbbbpBBBjA".toList = some (82944,2894) := by decide +kernel

omit hp in
private theorem leaf26_7 : replay (82944,2894) "BjABBjABBBaJbaJbabaJbaJbbbaJbbaJbabbbbpB".toList = some (12582912,439812) := by decide +kernel

omit hp in
private theorem leaf26_8 : replay (12582912,439812) "BBjABABABjABABBjbaJbabbbbpBBBjABABaJbaJb".toList = some (1990656,69590) := by decide +kernel

omit hp in
private theorem leaf26_9 : replay (1990656,69590) "ababbbbpBBBjABjABABjABBjABjABj".toList = some (648,23) := by decide +kernel

include hb in
private theorem leaf26 : Descent P 1152 40 :=
  chain_leaf 1152 40 (648,23) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf26_0 t (replay_sound hp hb _ _ _ leaf26_1 t (replay_sound hp hb _ _ _ leaf26_2 t (replay_sound hp hb _ _ _ leaf26_3 t (replay_sound hp hb _ _ _ leaf26_4 t (replay_sound hp hb _ _ _ leaf26_5 t (replay_sound hp hb _ _ _ leaf26_6 t (replay_sound hp hb _ _ _ leaf26_7 t (replay_sound hp hb _ _ _ leaf26_8 t (replay_sound hp hb _ _ _ leaf26_9 t h)))))))))))

omit hp in
private theorem leaf27_0 : replay (1152,424) "BBBABaJbaJbaJbbaJbabbbbpBBBjABJbaJbaJbab".toList = some (3538944,1302642) := by decide +kernel

omit hp in
private theorem leaf27_1 : replay (3538944,1302642) "bbbpBBBjABABBBABjABBABJbbaJbaJbaJbaJbabb".toList = some (47775744,17586252) := by decide +kernel

omit hp in
private theorem leaf27_2 : replay (47775744,17586252) "bbpBBBjbaJbaJbababbbbpBBBjABjABABjABBBAB".toList = some (2239488,824358) := by decide +kernel

omit hp in
private theorem leaf27_3 : replay (2239488,824358) "BjABABBaJbaJbaJbbabababbbbpBBBjABjABjAbp".toList = some (165888,61064) := by decide +kernel

omit hp in
private theorem leaf27_4 : replay (165888,61064) "BBBABjABABJbaJbaJbabaJbaJbabababbbbpBBBj".toList = some (21233664,7816491) := by decide +kernel

omit hp in
private theorem leaf27_5 : replay (21233664,7816491) "ABjABjABAppaJbaJbaJbababbbbpBBBjABjABABj".toList = some (110592,40711) := by decide +kernel

omit hp in
private theorem leaf27_6 : replay (110592,40711) "ABBjABABAJbaJbaJbaJbaJbabaJbabbbbpbpBBBA".toList = some (3538944,1303034) := by decide +kernel

omit hp in
private theorem leaf27_7 : replay (3538944,1303034) "BABBABBABABJbbaJbaJbbbabbbbpBBBjABBABBjA".toList = some (1679616,618434) := by decide +kernel

omit hp in
private theorem leaf27_8 : replay (1679616,618434) "BABJbbaJbabbabbabbbbpBBBjAppBBBBBABJbbaJ".toList = some (10077696,3710613) := by decide +kernel

omit hp in
private theorem leaf27_9 : replay (10077696,3710613) "babababababbbbpBBBjABjABjABjABjABABABjAB".toList = some (1944,717) := by decide +kernel

omit hp in
private theorem leaf27_10 : replay (1944,717) "j".toList = some (648,239) := by decide +kernel

include hb in
private theorem leaf27 : Descent P 1152 424 :=
  chain_leaf 1152 424 (648,239) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf27_0 t (replay_sound hp hb _ _ _ leaf27_1 t (replay_sound hp hb _ _ _ leaf27_2 t (replay_sound hp hb _ _ _ leaf27_3 t (replay_sound hp hb _ _ _ leaf27_4 t (replay_sound hp hb _ _ _ leaf27_5 t (replay_sound hp hb _ _ _ leaf27_6 t (replay_sound hp hb _ _ _ leaf27_7 t (replay_sound hp hb _ _ _ leaf27_8 t (replay_sound hp hb _ _ _ leaf27_9 t (replay_sound hp hb _ _ _ leaf27_10 t h))))))))))))

omit hp in
private theorem leaf28_0 : replay (1152,808) "BBBABaJbaJbaJbbaJbabbbbpbpBBBABABABABBJb".toList = some (104976,73638) := by decide +kernel

omit hp in
private theorem leaf28_1 : replay (104976,73638) "bbaJbaJbbaJbaJbaJbbabbbbpBBBjABBBABBAppB".toList = some (1679616,1178184) := by decide +kernel

omit hp in
private theorem leaf28_2 : replay (1679616,1178184) "BBBABJbbaJbaJbbaJbabbbbpBBBjABABABABBBJb".toList = some (76527504,53681022) := by decide +kernel

omit hp in
private theorem leaf28_3 : replay (76527504,53681022) "bbbaJbabbbabbbbpBBBjABBABABJbbaJbaJbbbab".toList = some (95551488,67025610) := by decide +kernel

omit hp in
private theorem leaf28_4 : replay (95551488,67025610) "bbbpBBBjABBABBjABABjABBJbbbaJbbaJbaJbbaJ".toList = some (214990848,150807765) := by decide +kernel

omit hp in
private theorem leaf28_5 : replay (214990848,150807765) "babbbabbbbpBBBjABBABABABABjABABjABJbbabb".toList = some (373248,261820) := by decide +kernel

omit hp in
private theorem leaf28_6 : replay (373248,261820) "aJbabababbbbpBBBjABjABjABABABABBBaJbaJba".toList = some (839808,589227) := by decide +kernel

omit hp in
private theorem leaf28_7 : replay (839808,589227) "JbbabaJbabbaJbabbbbpBBBjABABABBjABBjbaJb".toList = some (995328,698342) := by decide +kernel

omit hp in
private theorem leaf28_8 : replay (995328,698342) "abbbbpBBBjABABBjApBBBBaJbaJbaJbbaJbbabbb".toList = some (5308416,3724584) := by decide +kernel

omit hp in
private theorem leaf28_9 : replay (5308416,3724584) "bpBBBjABBBAJbaJbabababbbbpBBBjABjABjABAB".toList = some (186624,130944) := by decide +kernel

omit hp in
private theorem leaf28_10 : replay (186624,130944) "BaJbaJbabaJbababbbbpBBBjABjABABApBBaJbaJ".toList = some (13436928,9427953) := by decide +kernel

omit hp in
private theorem leaf28_11 : replay (13436928,9427953) "baJbbabbbbpbpbpBBBjABBABjABjABjABjABj".toList = some (648,455) := by decide +kernel

include hb in
private theorem leaf28 : Descent P 1152 808 :=
  chain_leaf 1152 808 (648,455) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf28_0 t (replay_sound hp hb _ _ _ leaf28_1 t (replay_sound hp hb _ _ _ leaf28_2 t (replay_sound hp hb _ _ _ leaf28_3 t (replay_sound hp hb _ _ _ leaf28_4 t (replay_sound hp hb _ _ _ leaf28_5 t (replay_sound hp hb _ _ _ leaf28_6 t (replay_sound hp hb _ _ _ leaf28_7 t (replay_sound hp hb _ _ _ leaf28_8 t (replay_sound hp hb _ _ _ leaf28_9 t (replay_sound hp hb _ _ _ leaf28_10 t (replay_sound hp hb _ _ _ leaf28_11 t h)))))))))))))

omit hp in
private theorem leaf29_0 : replay (1152,232) "BBBABBaJbaJbabaJbabaJbaJbaJbaJbbabbbbpBB".toList = some (37748736,7605918) := by decide +kernel

omit hp in
private theorem leaf29_1 : replay (37748736,7605918) "BjABBBABBABABjABjABBJbbbaJbaJbabbaJbabbb".toList = some (56623104,11408904) := by decide +kernel

omit hp in
private theorem leaf29_2 : replay (56623104,11408904) "bpbpbpBBBjABjABjAbpBBBjABABABBBaJbaJbaJb".toList = some (1679616,338646) := by decide +kernel

omit hp in
private theorem leaf29_3 : replay (1679616,338646) "babaJbabbaJbabbbbpBBBjABABABBjABBjbaJbab".toList = some (1327104,267570) := by decide +kernel

omit hp in
private theorem leaf29_4 : replay (1327104,267570) "bbbpBBBjABABBjApBBBBaJbaJbaJbbaJbbabbbbp".toList = some (1769472,356792) := by decide +kernel

omit hp in
private theorem leaf29_5 : replay (1769472,356792) "BBBjABBBAJbaJbabababbbbpBBBjABjABjABABBa".toList = some (559872,112895) := by decide +kernel

omit hp in
private theorem leaf29_6 : replay (559872,112895) "JbaJbabaJbababbbbpBBBjABjABABApBBaJbaJba".toList = some (17915904,3612651) := by decide +kernel

omit hp in
private theorem leaf29_7 : replay (17915904,3612651) "JbbabbbbpbpbpBBBjABBABjABjABjABjABj".toList = some (648,131) := by decide +kernel

include hb in
private theorem leaf29 : Descent P 1152 232 :=
  chain_leaf 1152 232 (648,131) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf29_0 t (replay_sound hp hb _ _ _ leaf29_1 t (replay_sound hp hb _ _ _ leaf29_2 t (replay_sound hp hb _ _ _ leaf29_3 t (replay_sound hp hb _ _ _ leaf29_4 t (replay_sound hp hb _ _ _ leaf29_5 t (replay_sound hp hb _ _ _ leaf29_6 t (replay_sound hp hb _ _ _ leaf29_7 t h)))))))))

omit hp in
private theorem leaf30_0 : replay (1152,616) "BBBABaJbaJbaJbbaJbabbbbpBBBjABABABABBJba".toList = some (209952,112283) := by decide +kernel

omit hp in
private theorem leaf30_1 : replay (209952,112283) "JbaJbaJbbaJbbbababbbbpBBBjABjABBBjABjABB".toList = some (93312,49905) := by decide +kernel

omit hp in
private theorem leaf30_2 : replay (93312,49905) "jABjABBBaJbaJbaJbbaJbaJbaJbababbbbpBBBjA".toList = some (5308416,2839622) := by decide +kernel

omit hp in
private theorem leaf30_3 : replay (5308416,2839622) "BjABABjABBjABBABBJbbaJbaJbabbbbpbpbpbpBB".toList = some (82944,44370) := by decide +kernel

omit hp in
private theorem leaf30_4 : replay (82944,44370) "BABjABBBBaJbaJbaJbbaJbbabbbbpBBBjABBBAJb".toList = some (3359232,1797094) := by decide +kernel

omit hp in
private theorem leaf30_5 : replay (3359232,1797094) "aJbabababbbbpBBBjABjABjABAppaJbaJbaJbaba".toList = some (5308416,2839779) := by decide +kernel

omit hp in
private theorem leaf30_6 : replay (5308416,2839779) "bbbbpBBBjABjABABjABBjABjABj".toList = some (648,347) := by decide +kernel

include hb in
private theorem leaf30 : Descent P 1152 616 :=
  chain_leaf 1152 616 (648,347) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf30_0 t (replay_sound hp hb _ _ _ leaf30_1 t (replay_sound hp hb _ _ _ leaf30_2 t (replay_sound hp hb _ _ _ leaf30_3 t (replay_sound hp hb _ _ _ leaf30_4 t (replay_sound hp hb _ _ _ leaf30_5 t (replay_sound hp hb _ _ _ leaf30_6 t h))))))))

omit hp in
private theorem leaf31_0 : replay (1152,1000) "BBBABBaJbaJbabaJbaJbaJbaJbabbbbpBBBjABAB".toList = some (2985984,2592300) := by decide +kernel

omit hp in
private theorem leaf31_1 : replay (2985984,2592300) "BBABABjABjAbpBaJbaJbaJbbbbbaJbaJbabbbbpB".toList = some (4718592,4096452) := by decide +kernel

omit hp in
private theorem leaf31_2 : replay (4718592,4096452) "BBjABABaJbaJbababbbbpBBBjABjABABjABjAbbb".toList = some (16384,14224) := by decide +kernel

omit hp in
private theorem leaf31_3 : replay (16384,14224) "pBBBABABABaJbaJbaJbaJbaJbabbbbpbpbpBBBjA".toList = some (147456,128030) := by decide +kernel

omit hp in
private theorem leaf31_4 : replay (147456,128030) "BjABBBABjABBBBaJbaJbaJbbaJbbabbbbpBBBjAB".toList = some (1492992,1296372) := by decide +kernel

omit hp in
private theorem leaf31_5 : replay (1492992,1296372) "BBAJbaJbabababbbbpBBBjABjABjABABaJbaJbab".toList = some (3981312,3457010) := by decide +kernel

omit hp in
private theorem leaf31_6 : replay (3981312,3457010) "ababbbbpBBBjABjABjABABBBABJbbaJbabababbb".toList = some (393216,341448) := by decide +kernel

omit hp in
private theorem leaf31_7 : replay (393216,341448) "bpBBBjABjABjABABABaJbaJbababbbbpBBBjABjA".toList = some (2304,2002) := by decide +kernel

omit hp in
private theorem leaf31_8 : replay (2304,2002) "BABj".toList = some (864,751) := by decide +kernel

include hb in
private theorem leaf31 : Descent P 1152 1000 :=
  chain_leaf 1152 1000 (864,751) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf31_0 t (replay_sound hp hb _ _ _ leaf31_1 t (replay_sound hp hb _ _ _ leaf31_2 t (replay_sound hp hb _ _ _ leaf31_3 t (replay_sound hp hb _ _ _ leaf31_4 t (replay_sound hp hb _ _ _ leaf31_5 t (replay_sound hp hb _ _ _ leaf31_6 t (replay_sound hp hb _ _ _ leaf31_7 t (replay_sound hp hb _ _ _ leaf31_8 t h))))))))))

omit hp in
private theorem leaf32_0 : replay (384,136) "BBBABj".toList = some (324,115) := by decide +kernel

include hb in
private theorem leaf32 : Descent P 384 136 :=
  chain_leaf 384 136 (324,115) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf32_0 t h))

omit hp in
private theorem leaf33_0 : replay (384,328) "BBBABJbaJbaJbaJbaJbaJbabaJbabbbbpBBBjABA".toList = some (884736,756092) := by decide +kernel

omit hp in
private theorem leaf33_1 : replay (884736,756092) "BBABBABABJbbaJbaJbbbabbbbpBBBjABBABBjABA".toList = some (419904,358850) := by decide +kernel

omit hp in
private theorem leaf33_2 : replay (419904,358850) "BABJbbaJbabbbbpbpBBBABABJbaJbaJbabaJbaJb".toList = some (214990848,183731990) := by decide +kernel

omit hp in
private theorem leaf33_3 : replay (214990848,183731990) "abbbabbbbpbpBBBABBABJbaJbaJbabbbbpBBBjAB".toList = some (127401984,108878223) := by decide +kernel

omit hp in
private theorem leaf33_4 : replay (127401984,108878223) "ABBBABABjABBABJbbaJbababbbbpBBBjABjABABB".toList = some (11337408,9688995) := by decide +kernel

omit hp in
private theorem leaf33_5 : replay (11337408,9688995) "ABJbaJbaJbabbbbpBBBjbbababbbbpbpbpBBBjAB".toList = some (663552,567075) := by decide +kernel

omit hp in
private theorem leaf33_6 : replay (663552,567075) "ABABjABBJbbaJbaJbabaJbbaJbaJbabbbbpBBBjA".toList = some (18874368,16130282) := by decide +kernel

omit hp in
private theorem leaf33_7 : replay (18874368,16130282) "BABBBBABjAppBBBABBjABJbbaJbabaJbabbbbpBB".toList = some (26873856,22966758) := by decide +kernel

omit hp in
private theorem leaf33_8 : replay (26873856,22966758) "BjbbaJbaJbbbabbbbpBBBjABBABBjABABBABBBBB".toList = some (12754584,10900251) := by decide +kernel

omit hp in
private theorem leaf33_9 : replay (12754584,10900251) "JbbbbbaJbaJbabbbbpbpbpbpbpbpBBBABABjABAB".toList = some (23328,19938) := by decide +kernel

omit hp in
private theorem leaf33_10 : replay (23328,19938) "BABJbaJbaJbabbbbpBBBjABABBBJbbaJbaJbaJbb".toList = some (13436928,11484644) := by decide +kernel

omit hp in
private theorem leaf33_11 : replay (13436928,11484644) "aJbbbabbbbpBBBjABBApBBBABBApaJbaJbbaJbba".toList = some (80621568,68907879) := by decide +kernel

omit hp in
private theorem leaf33_12 : replay (80621568,68907879) "bbabababbbbpbpBBBABjABjApbpBBBABBjABjABJ".toList = some (52488,44865) := by decide +kernel

omit hp in
private theorem leaf33_13 : replay (52488,44865) "bbabaJbaJbaJbaJbaJbababbbbpBBBjABjABABjA".toList = some (221184,189052) := by decide +kernel

omit hp in
private theorem leaf33_14 : replay (221184,189052) "BBABBABjABABBaJbaJbaJbaJbaJbababbbbpBBBj".toList = some (35831808,30626955) := by decide +kernel

omit hp in
private theorem leaf33_15 : replay (35831808,30626955) "bbababbbbpBBBjABjABBjABBBBBBBABBJbbbaJba".toList = some (30233088,25841595) := by decide +kernel

omit hp in
private theorem leaf33_16 : replay (30233088,25841595) "bababababababbbbpBBBjABjABjABjABjABjABjA".toList = some (2304,1970) := by decide +kernel

omit hp in
private theorem leaf33_17 : replay (2304,1970) "BABjABA".toList = some (324,278) := by decide +kernel

include hb in
private theorem leaf33 : Descent P 384 328 :=
  chain_leaf 384 328 (324,278) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf33_0 t (replay_sound hp hb _ _ _ leaf33_1 t (replay_sound hp hb _ _ _ leaf33_2 t (replay_sound hp hb _ _ _ leaf33_3 t (replay_sound hp hb _ _ _ leaf33_4 t (replay_sound hp hb _ _ _ leaf33_5 t (replay_sound hp hb _ _ _ leaf33_6 t (replay_sound hp hb _ _ _ leaf33_7 t (replay_sound hp hb _ _ _ leaf33_8 t (replay_sound hp hb _ _ _ leaf33_9 t (replay_sound hp hb _ _ _ leaf33_10 t (replay_sound hp hb _ _ _ leaf33_11 t (replay_sound hp hb _ _ _ leaf33_12 t (replay_sound hp hb _ _ _ leaf33_13 t (replay_sound hp hb _ _ _ leaf33_14 t (replay_sound hp hb _ _ _ leaf33_15 t (replay_sound hp hb _ _ _ leaf33_16 t (replay_sound hp hb _ _ _ leaf33_17 t h)))))))))))))))))))

omit hp in
private theorem leaf34_0 : replay (96,72) "b".toList = some (64,48) := by decide +kernel

include hb in
private theorem leaf34 : Descent P 96 72 :=
  chain_leaf 96 72 (64,48) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf34_0 t h))

omit hp in
private theorem leaf35_0 : replay (32,24) "BBBjA".toList = some (18,14) := by decide +kernel

include hb in
private theorem leaf35 : Descent P 32 24 :=
  chain_leaf 32 24 (18,14) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf35_0 t h))

omit hp in
private theorem leaf36_0 : replay (16,16) "p".toList = some (8,8) := by decide +kernel

include hb in
private theorem leaf36 : Descent P 16 16 :=
  chain_leaf 16 16 (8,8) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf36_0 t h))

omit hp in
private theorem leaf37_0 : replay (4,6) "BA".toList = some (3,5) := by decide +kernel

include hb in
private theorem leaf37 : Descent P 4 6 :=
  chain_leaf 4 6 (3,5) (by decide) (fun t h => (replay_sound hp hb _ _ _ leaf37_0 t h))

include hb in
private theorem root_sound : Descent P 1 3 :=
  (splitTwo (leaf0 hp hb) (splitTwo (splitTwo (splitTwo (leaf1 hp hb) (splitTwo (leaf2 hp hb) (splitThree (splitTwo (splitTwo (leaf3 hp hb) (splitThree (leaf4 hp hb) (leaf5 hp hb) (leaf6 hp hb))) (splitTwo (splitThree (leaf7 hp hb) (leaf8 hp hb) (leaf9 hp hb)) (leaf10 hp hb))) (leaf11 hp hb) (splitTwo (splitTwo (splitThree (leaf12 hp hb) (leaf13 hp hb) (leaf14 hp hb)) (leaf15 hp hb)) (splitTwo (leaf16 hp hb) (splitThree (leaf17 hp hb) (leaf18 hp hb) (leaf19 hp hb))))))) (splitTwo (splitTwo (splitThree (splitTwo (splitTwo (leaf20 hp hb) (leaf21 hp hb)) (splitTwo (leaf22 hp hb) (splitThree (leaf23 hp hb) (leaf24 hp hb) (leaf25 hp hb)))) (splitTwo (splitTwo (splitThree (leaf26 hp hb) (leaf27 hp hb) (leaf28 hp hb)) (splitThree (leaf29 hp hb) (leaf30 hp hb) (leaf31 hp hb))) (splitTwo (leaf32 hp hb) (leaf33 hp hb))) (leaf34 hp hb)) (leaf35 hp hb)) (leaf36 hp hb))) (leaf37 hp hb)))

include hb in
/-- **Level 3 suffices.** A shortcut-invariant label with `P 1` and the level-3 binary comparison
holds at every positive integer. -/
theorem label_of_binary (h1 : P 1) : ∀ n, 0 < n → P n := by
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
/-- The Collatz conjecture is equivalent to the level-3 binary comparison. -/
theorem collatz_iff_binary :
    (∀ n, 0 < n → ReachesOne n) ↔ Binary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_binary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

omit hp in
/-- The Collatz conjecture is equivalent to the forward tower jump at crests divisible by `3^3`. -/
theorem collatz_iff_level :
    (∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 3 ReachesOne := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression reaches_invariant 3 (by decide)]
  exact collatz_iff_binary

#print axioms label_of_binary
#print axioms collatz_iff_binary
#print axioms collatz_iff_level

end CollatzConjecture.TowerJumpLevelThree
