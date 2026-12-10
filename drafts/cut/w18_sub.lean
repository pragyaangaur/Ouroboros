import Collatz.Ledger.MixedResiduesMore

/-! # Row 4955 / row 196 overlap: arm identities and `Q(B) ↔ Q(C)` (n-49707da2f9)

`k = 1675348 + 2^20 t`, `B = 10+144k`, `C = 10+108k`, `c3 = 10+72k`. Every identity has fixed
length with parities forced by the slope in `t`. -/

namespace CollatzConjecture.Row4955Row196Overlap
open CollatzConjecture

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

theorem arm_B (t : ℕ) : shortcutStep^[5] (241250122+150994944*t) = shortcutStep^[0] (22617199+14155776*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (241250122+150994944*t) = 120625061+75497472*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (120625061+75497472*t) = 180937592+113246208*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (180937592+113246208*t) = 90468796+56623104*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (90468796+56623104*t) = 45234398+28311552*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (45234398+28311552*t) = 22617199+14155776*t by rw [step_even (by omega)]; omega]

theorem arm_C (t : ℕ) : shortcutStep^[4] (180937594+113246208*t) = shortcutStep^[1] (22617199+14155776*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (180937594+113246208*t) = 90468797+56623104*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (90468797+56623104*t) = 135703196+84934656*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (135703196+84934656*t) = 67851598+42467328*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (67851598+42467328*t) = 33925799+21233664*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (22617199+14155776*t) = 33925799+21233664*t by rw [step_odd (by omega)]; omega]

theorem arm_9B (t : ℕ) : shortcutStep^[24] (2171251097+1358954496*t) = shortcutStep^[11] (795135+497664*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (2171251097+1358954496*t) = 3256876646+2038431744*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (3256876646+2038431744*t) = 1628438323+1019215872*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1628438323+1019215872*t) = 2442657485+1528823808*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2442657485+1528823808*t) = 3663986228+2293235712*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (3663986228+2293235712*t) = 1831993114+1146617856*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1831993114+1146617856*t) = 915996557+573308928*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (915996557+573308928*t) = 1373994836+859963392*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1373994836+859963392*t) = 686997418+429981696*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (686997418+429981696*t) = 343498709+214990848*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (343498709+214990848*t) = 515248064+322486272*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (515248064+322486272*t) = 257624032+161243136*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (257624032+161243136*t) = 128812016+80621568*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (128812016+80621568*t) = 64406008+40310784*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (64406008+40310784*t) = 32203004+20155392*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (32203004+20155392*t) = 16101502+10077696*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (16101502+10077696*t) = 8050751+5038848*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (8050751+5038848*t) = 12076127+7558272*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (12076127+7558272*t) = 18114191+11337408*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (18114191+11337408*t) = 27171287+17006112*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (27171287+17006112*t) = 40756931+25509168*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (40756931+25509168*t) = 61135397+38263752*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (61135397+38263752*t) = 91703096+57395628*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (91703096+57395628*t) = 45851548+28697814*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (45851548+28697814*t) = 22925774+14348907*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (795135+497664*t) = 1192703+746496*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1192703+746496*t) = 1789055+1119744*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1789055+1119744*t) = 2683583+1679616*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2683583+1679616*t) = 4025375+2519424*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (4025375+2519424*t) = 6038063+3779136*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (6038063+3779136*t) = 9057095+5668704*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (9057095+5668704*t) = 13585643+8503056*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (13585643+8503056*t) = 20378465+12754584*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (20378465+12754584*t) = 30567698+19131876*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (30567698+19131876*t) = 15283849+9565938*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (15283849+9565938*t) = 22925774+14348907*t by rw [step_odd (by omega)]; omega]

theorem arm_9C (t : ℕ) : shortcutStep^[17] (1628438345+1019215872*t) = shortcutStep^[6] (795135+497664*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (1628438345+1019215872*t) = 2442657518+1528823808*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2442657518+1528823808*t) = 1221328759+764411904*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1221328759+764411904*t) = 1831993139+1146617856*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1831993139+1146617856*t) = 2747989709+1719926784*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2747989709+1719926784*t) = 4121984564+2579890176*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (4121984564+2579890176*t) = 2060992282+1289945088*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (2060992282+1289945088*t) = 1030496141+644972544*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1030496141+644972544*t) = 1545744212+967458816*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1545744212+967458816*t) = 772872106+483729408*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (772872106+483729408*t) = 386436053+241864704*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (386436053+241864704*t) = 579654080+362797056*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (579654080+362797056*t) = 289827040+181398528*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (289827040+181398528*t) = 144913520+90699264*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (144913520+90699264*t) = 72456760+45349632*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (72456760+45349632*t) = 36228380+22674816*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (36228380+22674816*t) = 18114190+11337408*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (18114190+11337408*t) = 9057095+5668704*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (795135+497664*t) = 1192703+746496*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1192703+746496*t) = 1789055+1119744*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1789055+1119744*t) = 2683583+1679616*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2683583+1679616*t) = 4025375+2519424*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (4025375+2519424*t) = 6038063+3779136*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (6038063+3779136*t) = 9057095+5668704*t by rw [step_odd (by omega)]; omega]

theorem arm_9c3 (t : ℕ) : shortcutStep^[23] (1085625593+679477248*t) = shortcutStep^[11] (795135+497664*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (1085625593+679477248*t) = 1628438390+1019215872*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1628438390+1019215872*t) = 814219195+509607936*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (814219195+509607936*t) = 1221328793+764411904*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1221328793+764411904*t) = 1831993190+1146617856*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1831993190+1146617856*t) = 915996595+573308928*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (915996595+573308928*t) = 1373994893+859963392*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1373994893+859963392*t) = 2060992340+1289945088*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2060992340+1289945088*t) = 1030496170+644972544*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (1030496170+644972544*t) = 515248085+322486272*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (515248085+322486272*t) = 772872128+483729408*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (772872128+483729408*t) = 386436064+241864704*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (386436064+241864704*t) = 193218032+120932352*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (193218032+120932352*t) = 96609016+60466176*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (96609016+60466176*t) = 48304508+30233088*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (48304508+30233088*t) = 24152254+15116544*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (24152254+15116544*t) = 12076127+7558272*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (12076127+7558272*t) = 18114191+11337408*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (18114191+11337408*t) = 27171287+17006112*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (27171287+17006112*t) = 40756931+25509168*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (40756931+25509168*t) = 61135397+38263752*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (61135397+38263752*t) = 91703096+57395628*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (91703096+57395628*t) = 45851548+28697814*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (45851548+28697814*t) = 22925774+14348907*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (795135+497664*t) = 1192703+746496*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1192703+746496*t) = 1789055+1119744*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (1789055+1119744*t) = 2683583+1679616*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (2683583+1679616*t) = 4025375+2519424*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (4025375+2519424*t) = 6038063+3779136*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (6038063+3779136*t) = 9057095+5668704*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (9057095+5668704*t) = 13585643+8503056*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (13585643+8503056*t) = 20378465+12754584*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (20378465+12754584*t) = 30567698+19131876*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (30567698+19131876*t) = 15283849+9565938*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (15283849+9565938*t) = 22925774+14348907*t by rw [step_odd (by omega)]; omega]

theorem arm_c3 (t : ℕ) : shortcutStep^[8] (120625066+75497472*t) = shortcutStep^[2] (628255+393216*t) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show shortcutStep (120625066+75497472*t) = 60312533+37748736*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (60312533+37748736*t) = 90468800+56623104*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (90468800+56623104*t) = 45234400+28311552*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (45234400+28311552*t) = 22617200+14155776*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (22617200+14155776*t) = 11308600+7077888*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (11308600+7077888*t) = 5654300+3538944*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (5654300+3538944*t) = 2827150+1769472*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (2827150+1769472*t) = 1413575+884736*t by rw [step_even (by omega)]; omega]
  rw [show shortcutStep (628255+393216*t) = 942383+589824*t by rw [step_odd (by omega)]; omega]
  rw [show shortcutStep (942383+589824*t) = 1413575+884736*t by rw [step_odd (by omega)]; omega]

/-- `B = 10 + 144 k`, `k = 1675348 + 2^20 t`: `Q(B) ↔ (P n1 ↔ P n2)`. -/
theorem qB_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (10+144*(1675348+2^20*t)) ↔ P (9*(10+144*(1675348+2^20*t))-1)) ↔
      (P (795135+497664*t) ↔ P (22617199+14155776*t)) := by
  rw [show 10+144*(1675348+2^20*t) = 241250122+150994944*t by ring,
    show 9*(241250122+150994944*t)-1 = 2171251097+1358954496*t by omega]
  have a := iter_label hp 5 (241250122+150994944*t)
  rw [arm_B] at a; simp only [Function.iterate_zero_apply] at a
  have b := iter_label hp 24 (2171251097+1358954496*t)
  rw [arm_9B, ← iter_label hp 11] at b
  rw [a, b]; exact Iff.comm

/-- `C = 10 + 108 k`: `Q(C) ↔ (P n1 ↔ P n2)`. -/
theorem qC_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (10+108*(1675348+2^20*t)) ↔ P (9*(10+108*(1675348+2^20*t))-1)) ↔
      (P (795135+497664*t) ↔ P (22617199+14155776*t)) := by
  rw [show 10+108*(1675348+2^20*t) = 180937594+113246208*t by ring,
    show 9*(180937594+113246208*t)-1 = 1628438345+1019215872*t by omega]
  have a := iter_label hp 4 (180937594+113246208*t)
  rw [arm_C, ← iter_label hp 1] at a
  have b := iter_label hp 17 (1628438345+1019215872*t)
  rw [arm_9C, ← iter_label hp 6] at b
  rw [a, b]; exact Iff.comm

/-- `c3 = 10 + 72 k`: `Q(c3) ↔ (P n1 ↔ P e1)`. -/
theorem qc3_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (10+72*(1675348+2^20*t)) ↔ P (9*(10+72*(1675348+2^20*t))-1)) ↔
      (P (795135+497664*t) ↔ P (628255+393216*t)) := by
  rw [show 10+72*(1675348+2^20*t) = 120625066+75497472*t by ring,
    show 9*(120625066+75497472*t)-1 = 1085625593+679477248*t by omega]
  have a := iter_label hp 8 (120625066+75497472*t)
  rw [arm_c3, ← iter_label hp 2] at a
  have b := iter_label hp 23 (1085625593+679477248*t)
  rw [arm_9c3, ← iter_label hp 11] at b
  rw [a, b]; exact Iff.comm

/-- Hence `Q(B) ↔ Q(C)`: paying `B` by `C` removes no obligation. -/
theorem qB_iff_qC {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (10+144*(1675348+2^20*t)) ↔ P (9*(10+144*(1675348+2^20*t))-1)) ↔
      (P (10+108*(1675348+2^20*t)) ↔ P (9*(10+108*(1675348+2^20*t))-1)) :=
  (qB_iff hp t).trans (qC_iff hp t).symm

#print axioms qB_iff
#print axioms qC_iff
#print axioms qc3_iff
#print axioms qB_iff_qC
end CollatzConjecture.Row4955Row196Overlap
