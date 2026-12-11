import Collatz.Community.Ledger.AffineWord

/-!
# Gated affine move words for the (2;1,4) comparison

Extends `AffineWord` with two gate moves. `G` goes from a (2;1,4) parent `c` to `9c-1`, and `R`
goes back from `9c-1` to `c`. Each gate step uses `Q P c` at the affine parent it passes through,
and `grun` returns the list of those parents. `q_of_gwords` proves `Q` on a whole affine family of
parents from `Q` at every gate parent, and `gates_below` turns the `decide`-checkable `gatesBelow`
into the statement that each gate parent is a (2;1,4) parent strictly below the target, for every
`t`. This is the shape an induction on the parent needs.
-/

namespace CollatzConjecture.AffineGate

open AffineWord
open TriplingProfile214 (Q target_iff)

inductive GMove | m (x : AffineWord.Move) | G | R
  deriving DecidableEq

open GMove

def gstep : GMove → ℕ × ℕ → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | m x, a => (AffineWord.step x a).map (fun y => (y, []))
  | G, (a, b) => if 1 ≤ a then some ((9*a-1, 9*b), [(a, b)]) else none
  | R, (a, b) => if (a+1) % 9 = 0 ∧ b % 9 = 0 ∧ 1 ≤ (a+1)/9 then some (((a+1)/9, b/9), [((a+1)/9, b/9)]) else none

def grun : List GMove → ℕ × ℕ → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | [], x => some (x, [])
  | g :: w, x => match gstep g x with
    | none => none
    | some (y, l) => match grun w y with
      | none => none
      | some (z, l') => some (z, l ++ l')

theorem gstep_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (g : GMove)
    (x y : ℕ × ℕ) (l : List (ℕ × ℕ)) (hs : gstep g x = some (y, l)) (t : ℕ)
    (hq : ∀ c ∈ l, Q P (c.1 + c.2*t)) :
    P (x.1 + x.2*t) ↔ P (y.1 + y.2*t) := by
  obtain ⟨a, b⟩ := x
  cases g with
  | m mv =>
    simp only [gstep, Option.map_eq_some_iff, Prod.mk.injEq] at hs
    obtain ⟨y', hy', rfl, -⟩ := hs
    exact AffineWord.step_sound hp mv _ _ hy' t
  | G =>
    simp only [gstep] at hs
    split_ifs at hs with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have h := hq (a, b) (by simp)
      unfold Q at h
      dsimp only at h ⊢
      rw [show 9*a-1 + 9*b*t = 9*(a+b*t)-1 by
        have : 9*b*t = 9*(b*t) := by ring
        rw [this]; omega]
      exact h
    all_goals simp at hs
  | R =>
    simp only [gstep] at hs
    split_ifs at hs with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have h := hq ((a+1)/9, b/9) (by simp)
      unfold Q at h
      dsimp only at h ⊢
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨e, rfl⟩ : ∃ e, b = 9*e := ⟨b/9, by omega⟩
      rw [show 9*e/9 = e by omega] at h ⊢
      rw [show 9*((a+1)/9 + e*t)-1 = a + 9*e*t by
        have : 9*e*t = 9*(e*t) := by ring
        rw [this]; omega] at h
      exact h.symm
    all_goals simp at hs

theorem grun_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (w : List GMove) (x z : ℕ × ℕ) (l : List (ℕ × ℕ)), grun w x = some (z, l) → ∀ t,
      (∀ c ∈ l, Q P (c.1 + c.2*t)) → (P (x.1 + x.2*t) ↔ P (z.1 + z.2*t))
  | [], x, z, l, hr, t, _ => by
    simp only [grun, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, -⟩ := hr; rfl
  | g :: w, x, z, l, hr, t, hq => by
    simp only [grun] at hr
    cases hg : gstep g x with
    | none => rw [hg] at hr; simp at hr
    | some yl =>
      obtain ⟨y, l1⟩ := yl
      rw [hg] at hr
      dsimp only at hr
      cases hw : grun w y with
      | none => rw [hw] at hr; simp at hr
      | some zl =>
        obtain ⟨z', l2⟩ := zl
        rw [hw] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact (gstep_sound hp g x y l1 hg t (fun c hc => hq c (List.mem_append_left _ hc))).trans
          (grun_sound hp w y z' l2 hw t (fun c hc => hq c (List.mem_append_right _ hc)))

/-- The gate parents of a certificate, from both arms. -/
def gates (K M : ℕ) (wu wv : List GMove) : List (ℕ × ℕ) :=
  ((grun wu (5+72*K, 72*M)).map Prod.snd).getD [] ++ ((grun wv (101+1458*K, 1458*M)).map Prod.snd).getD []

/-- Checkable certificate: both arms run and end at the same affine form. -/
def valid (K M : ℕ) (wu wv : List GMove) : Bool :=
  match grun wu (5+72*K, 72*M), grun wv (101+1458*K, 1458*M) with
  | some (z, _), some (z', _) => z == z'
  | _, _ => false

/-- Every gate parent `c + d t` is a (2;1,4) parent below `10+144(K+Mt)`. -/
def gatesBelow (K M : ℕ) (wu wv : List GMove) : Bool :=
  (gates K M wu wv).all (fun c => c.1 % 144 == 10 && c.2 % 144 == 0 && c.1 < 10+144*K && c.2 ≤ 144*M)

theorem q_of_gwords {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (K M : ℕ)
    (wu wv : List GMove) (hv : valid K M wu wv = true) (t : ℕ)
    (hq : ∀ c ∈ gates K M wu wv, Q P (c.1 + c.2*t)) :
    Q P (10+144*(K+M*t)) := by
  rw [target_iff hp, show 5+72*(K+M*t) = (5+72*K) + (72*M)*t by ring,
    show 101+1458*(K+M*t) = (101+1458*K) + (1458*M)*t by ring]
  unfold valid at hv
  unfold gates at hq
  split at hv
  · rename_i z lu z' lv hu hw
    have hz : z = z' := by simpa using hv
    subst hz
    rw [hu, hw] at hq
    simp only [Option.map_some, Option.getD_some] at hq
    exact (grun_sound hp wu _ z lu hu t (fun c hc => hq c (List.mem_append_left _ hc))).trans
      (grun_sound hp wv _ z lv hw t (fun c hc => hq c (List.mem_append_right _ hc))).symm
  · simp at hv

theorem gates_below {K M : ℕ} {wu wv : List GMove} (hb : gatesBelow K M wu wv = true) (t : ℕ) :
    ∀ c ∈ gates K M wu wv, (c.1 + c.2*t) % 144 = 10 ∧ c.1 + c.2*t < 10+144*(K+M*t) := by
  intro c hc
  unfold gatesBelow at hb
  have := List.all_eq_true.mp hb c hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  obtain ⟨e, he⟩ : ∃ e, c.2 = 144*e := ⟨c.2/144, by omega⟩
  rw [he] at h4 ⊢
  have h5 : e ≤ M := by omega
  have : 144*e*t ≤ 144*M*t := Nat.mul_le_mul_right t (by omega)
  constructor
  · rw [show 144*e*t = 144*(e*t) by ring]; omega
  · nlinarith

/-- Sanity: `Return214Cylinders.c182m512` as a gated certificate. -/
theorem sanity {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hc : Q P (9370+6912*t)) : Q P (10+144*(694+512*t)) :=
  q_of_gwords hp 694 512 [m .O, m .H, m .H, m .H]
    [m .O, m .H, m .O, m .H, m .H, m .H, m .H, m .O, m .H, m .O, m .h, m .h, m .o, m .o, m .o,
      m .o, m .h, m .o, R] (by decide) t (by
      intro c hc'
      have : gates 694 512 [m .O, m .H, m .H, m .H]
        [m .O, m .H, m .O, m .H, m .H, m .H, m .H, m .O, m .H, m .O, m .h, m .h, m .o, m .o, m .o,
          m .o, m .h, m .o, R] = [(9370, 6912)] := by decide
      rw [this] at hc'
      simp at hc'
      subst hc'
      exact hc)

end CollatzConjecture.AffineGate

#print axioms CollatzConjecture.AffineGate.sanity
#print axioms CollatzConjecture.AffineGate.gates_below
