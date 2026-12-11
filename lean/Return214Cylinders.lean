import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# (2;1,4) returns below the parent on whole 2-adic cylinders of k

Each theorem `c<r>m<M>` proves `Q P (10+144k)` for every `k ≡ r (mod M)` (k ≥ r+M), from `Q` at
smaller (2;1,4) parents only (each `_below` lemma gives `c < B` and `c ≡ 10 mod 144`). No other
profile is used. `c1239m2048` needs no gate at all: there `Q` holds outright. Found by the
restricted word search of part m-f3191c395625 (depth 26).
-/

namespace CollatzConjecture.Return214Cylinders

open TriplingProfile214 (Q target_iff)

theorem tO {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h1 : x % 2 = 1) (h2 : 2*y = 3*x+1) : P x ↔ P y := by
  have e : shortcutStep x = y := by
    rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega
  rw [← e]; exact hp x

theorem tH {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h1 : x % 2 = 0) (h2 : 2*y = x) : P x ↔ P y := by
  have e : shortcutStep x = y := by
    rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega
  rw [← e]; exact hp x

theorem tG {P : ℕ → Prop} {c y : ℕ} (hc : Q P c) (e : 9*c-1 = y) : P c ↔ P y := by
  unfold Q at hc; rw [e] at hc; exact hc

/-- `k ≡ 182 mod 512` (`k = 694 + 512 t`). -/
theorem c182m512 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (9370+6912*t)) :
    Q P (10+144*(694+512*t)) := by
  rw [target_iff hp, show 5+72*(694+512*t) = 49973+36864*t by ring,
    show 101+1458*(694+512*t) = 1011953+746496*t by ring]
  exact ((tO hp (x:=49973+36864*t) (y:=74960+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=74960+55296*t) (y:=37480+27648*t) (by omega) (by omega))
      |>.trans (tH hp (x:=37480+27648*t) (y:=18740+13824*t) (by omega) (by omega))
      |>.trans (tH hp (x:=18740+13824*t) (y:=9370+6912*t) (by omega) (by omega))).trans
    ((tO hp (x:=1011953+746496*t) (y:=1517930+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1517930+1119744*t) (y:=758965+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=758965+559872*t) (y:=1138448+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1138448+839808*t) (y:=569224+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=569224+419904*t) (y:=284612+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=284612+209952*t) (y:=142306+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=142306+104976*t) (y:=71153+52488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=71153+52488*t) (y:=106730+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=106730+78732*t) (y:=53365+39366*t) (by omega) (by omega))
      |>.trans (tO hp (x:=53365+39366*t) (y:=80048+59049*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=160096+118098*t) (y:=80048+59049*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=320192+236196*t) (y:=160096+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=213461+157464*t) (y:=320192+236196*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=142307+104976*t) (y:=213461+157464*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=94871+69984*t) (y:=142307+104976*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=63247+46656*t) (y:=94871+69984*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=126494+93312*t) (y:=63247+46656*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=84329+62208*t) (y:=126494+93312*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=84329+62208*t) hc0 (by omega)).symm)).symm
theorem c182m512_below0 (t : ℕ) : 9370+6912*t < 10+144*(694+512*t) ∧ (9370+6912*t) % 144 = 10 := by omega

/-- `k ≡ 246 mod 512` (`k = 758 + 512 t`). -/
theorem c246m512 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (10234+6912*t)) :
    Q P (10+144*(758+512*t)) := by
  rw [target_iff hp, show 5+72*(758+512*t) = 54581+36864*t by ring,
    show 101+1458*(758+512*t) = 1105265+746496*t by ring]
  exact ((tO hp (x:=54581+36864*t) (y:=81872+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=81872+55296*t) (y:=40936+27648*t) (by omega) (by omega))
      |>.trans (tH hp (x:=40936+27648*t) (y:=20468+13824*t) (by omega) (by omega))
      |>.trans (tH hp (x:=20468+13824*t) (y:=10234+6912*t) (by omega) (by omega))).trans
    ((tO hp (x:=1105265+746496*t) (y:=1657898+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1657898+1119744*t) (y:=828949+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=828949+559872*t) (y:=1243424+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1243424+839808*t) (y:=621712+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=621712+419904*t) (y:=310856+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=310856+209952*t) (y:=155428+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=155428+104976*t) (y:=77714+52488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=77714+52488*t) (y:=38857+26244*t) (by omega) (by omega))
      |>.trans (tO hp (x:=38857+26244*t) (y:=58286+39366*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=116572+78732*t) (y:=58286+39366*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=233144+157464*t) (y:=116572+78732*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=155429+104976*t) (y:=233144+157464*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=103619+69984*t) (y:=155429+104976*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=69079+46656*t) (y:=103619+69984*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=138158+93312*t) (y:=69079+46656*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=92105+62208*t) (y:=138158+93312*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=92105+62208*t) hc0 (by omega)).symm)).symm
theorem c246m512_below0 (t : ℕ) : 10234+6912*t < 10+144*(758+512*t) ∧ (10234+6912*t) % 144 = 10 := by omega

/-- `k ≡ 502 mod 512` (`k = 1014 + 512 t`). -/
theorem c502m512 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (13690+6912*t)) :
    Q P (10+144*(1014+512*t)) := by
  rw [target_iff hp, show 5+72*(1014+512*t) = 73013+36864*t by ring,
    show 101+1458*(1014+512*t) = 1478513+746496*t by ring]
  exact ((tO hp (x:=73013+36864*t) (y:=109520+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=109520+55296*t) (y:=54760+27648*t) (by omega) (by omega))
      |>.trans (tH hp (x:=54760+27648*t) (y:=27380+13824*t) (by omega) (by omega))
      |>.trans (tH hp (x:=27380+13824*t) (y:=13690+6912*t) (by omega) (by omega))).trans
    ((tO hp (x:=1478513+746496*t) (y:=2217770+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2217770+1119744*t) (y:=1108885+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1108885+559872*t) (y:=1663328+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1663328+839808*t) (y:=831664+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=831664+419904*t) (y:=415832+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=415832+209952*t) (y:=207916+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=207916+104976*t) (y:=103958+52488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=103958+52488*t) (y:=51979+26244*t) (by omega) (by omega))
      |>.trans (tO hp (x:=51979+26244*t) (y:=77969+39366*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=155938+78732*t) (y:=77969+39366*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=311876+157464*t) (y:=155938+78732*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=207917+104976*t) (y:=311876+157464*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=138611+69984*t) (y:=207917+104976*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=92407+46656*t) (y:=138611+69984*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=184814+93312*t) (y:=92407+46656*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=123209+62208*t) (y:=184814+93312*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=123209+62208*t) hc0 (by omega)).symm)).symm
theorem c502m512_below0 (t : ℕ) : 13690+6912*t < 10+144*(1014+512*t) ∧ (13690+6912*t) % 144 = 10 := by omega

/-- `k ≡ 22 mod 2048` (`k = 2070 + 2048 t`). -/
theorem c22m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (27946+27648*t)) :
    Q P (10+144*(2070+2048*t)) := by
  rw [target_iff hp, show 5+72*(2070+2048*t) = 149045+147456*t by ring,
    show 101+1458*(2070+2048*t) = 3018161+2985984*t by ring]
  exact ((tO hp (x:=149045+147456*t) (y:=223568+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=223568+221184*t) (y:=111784+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=111784+110592*t) (y:=55892+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=55892+55296*t) (y:=27946+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=3018161+2985984*t) (y:=4527242+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4527242+4478976*t) (y:=2263621+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2263621+2239488*t) (y:=3395432+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3395432+3359232*t) (y:=1697716+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1697716+1679616*t) (y:=848858+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=848858+839808*t) (y:=424429+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=424429+419904*t) (y:=636644+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=636644+629856*t) (y:=318322+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=318322+314928*t) (y:=159161+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=159161+157464*t) (y:=238742+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=238742+236196*t) (y:=119371+118098*t) (by omega) (by omega))
      |>.trans (tO hp (x:=119371+118098*t) (y:=179057+177147*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=358114+354294*t) (y:=179057+177147*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=716228+708588*t) (y:=358114+354294*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=477485+472392*t) (y:=716228+708588*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=318323+314928*t) (y:=477485+472392*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=212215+209952*t) (y:=318323+314928*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=424430+419904*t) (y:=212215+209952*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=282953+279936*t) (y:=424430+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=188635+186624*t) (y:=282953+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=377270+373248*t) (y:=188635+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=251513+248832*t) (y:=377270+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=251513+248832*t) hc0 (by omega)).symm)).symm
theorem c22m2048_below0 (t : ℕ) : 27946+27648*t < 10+144*(2070+2048*t) ∧ (27946+27648*t) % 144 = 10 := by omega

/-- `k ≡ 40 mod 2048` (`k = 2088 + 2048 t`). -/
theorem c40m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (225514+221184*t)) :
    Q P (10+144*(2088+2048*t)) := by
  rw [target_iff hp, show 5+72*(2088+2048*t) = 150341+147456*t by ring,
    show 101+1458*(2088+2048*t) = 3044405+2985984*t by ring]
  exact ((tO hp (x:=150341+147456*t) (y:=225512+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=225512+221184*t) (y:=112756+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=112756+110592*t) (y:=56378+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=56378+55296*t) (y:=28189+27648*t) (by omega) (by omega))
      |>.trans (tO hp (x:=28189+27648*t) (y:=42284+41472*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=84568+82944*t) (y:=42284+41472*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=169136+165888*t) (y:=84568+82944*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=112757+110592*t) (y:=169136+165888*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=225514+221184*t) (y:=112757+110592*t) (by omega) (by omega)).symm)
      |>.trans (tG (y:=2029625+1990656*t) hc0 (by omega))
      |>.trans (tO hp (x:=2029625+1990656*t) (y:=3044438+2985984*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3044438+2985984*t) (y:=1522219+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1522219+1492992*t) (y:=2283329+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2283329+2239488*t) (y:=3424994+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3424994+3359232*t) (y:=1712497+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1712497+1679616*t) (y:=2568746+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2568746+2519424*t) (y:=1284373+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1284373+1259712*t) (y:=1926560+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1926560+1889568*t) (y:=963280+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=963280+944784*t) (y:=481640+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=481640+472392*t) (y:=240820+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=240820+236196*t) (y:=120410+118098*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=80273+78732*t) (y:=120410+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=53515+52488*t) (y:=80273+78732*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=3044405+2985984*t) (y:=4566608+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4566608+4478976*t) (y:=2283304+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2283304+2239488*t) (y:=1141652+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1141652+1119744*t) (y:=570826+559872*t) (by omega) (by omega))
      |>.trans (tH hp (x:=570826+559872*t) (y:=285413+279936*t) (by omega) (by omega))
      |>.trans (tO hp (x:=285413+279936*t) (y:=428120+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=428120+419904*t) (y:=214060+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=214060+209952*t) (y:=107030+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=107030+104976*t) (y:=53515+52488*t) (by omega) (by omega))).symm
theorem c40m2048_below0 (t : ℕ) : 225514+221184*t < 10+144*(2088+2048*t) ∧ (225514+221184*t) % 144 = 10 := by omega

/-- `k ≡ 52 mod 2048` (`k = 2100 + 2048 t`). -/
theorem c52m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (226810+221184*t)) :
    Q P (10+144*(2100+2048*t)) := by
  rw [target_iff hp, show 5+72*(2100+2048*t) = 151205+147456*t by ring,
    show 101+1458*(2100+2048*t) = 3061901+2985984*t by ring]
  exact ((tO hp (x:=151205+147456*t) (y:=226808+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=226808+221184*t) (y:=113404+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=113404+110592*t) (y:=56702+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=56702+55296*t) (y:=28351+27648*t) (by omega) (by omega))
      |>.trans (tO hp (x:=28351+27648*t) (y:=42527+41472*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=85054+82944*t) (y:=42527+41472*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=170108+165888*t) (y:=85054+82944*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=113405+110592*t) (y:=170108+165888*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=226810+221184*t) (y:=113405+110592*t) (by omega) (by omega)).symm)
      |>.trans (tG (y:=2041289+1990656*t) hc0 (by omega))
      |>.trans (tO hp (x:=2041289+1990656*t) (y:=3061934+2985984*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3061934+2985984*t) (y:=1530967+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1530967+1492992*t) (y:=2296451+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2296451+2239488*t) (y:=3444677+3359232*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3444677+3359232*t) (y:=5167016+5038848*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5167016+5038848*t) (y:=2583508+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2583508+2519424*t) (y:=1291754+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1291754+1259712*t) (y:=645877+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=645877+629856*t) (y:=968816+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=968816+944784*t) (y:=484408+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=484408+472392*t) (y:=242204+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=242204+236196*t) (y:=121102+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=121102+118098*t) (y:=60551+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=40367+39366*t) (y:=60551+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=3061901+2985984*t) (y:=4592852+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4592852+4478976*t) (y:=2296426+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2296426+2239488*t) (y:=1148213+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1148213+1119744*t) (y:=1722320+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1722320+1679616*t) (y:=861160+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=861160+839808*t) (y:=430580+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=430580+419904*t) (y:=215290+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=215290+209952*t) (y:=107645+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=107645+104976*t) (y:=161468+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=161468+157464*t) (y:=80734+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=80734+78732*t) (y:=40367+39366*t) (by omega) (by omega))).symm
theorem c52m2048_below0 (t : ℕ) : 226810+221184*t < 10+144*(2100+2048*t) ∧ (226810+221184*t) % 144 = 10 := by omega

/-- `k ≡ 54 mod 2048` (`k = 2102 + 2048 t`). -/
theorem c54m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (28378+27648*t)) :
    Q P (10+144*(2102+2048*t)) := by
  rw [target_iff hp, show 5+72*(2102+2048*t) = 151349+147456*t by ring,
    show 101+1458*(2102+2048*t) = 3064817+2985984*t by ring]
  exact ((tO hp (x:=151349+147456*t) (y:=227024+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=227024+221184*t) (y:=113512+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=113512+110592*t) (y:=56756+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=56756+55296*t) (y:=28378+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=3064817+2985984*t) (y:=4597226+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4597226+4478976*t) (y:=2298613+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2298613+2239488*t) (y:=3447920+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3447920+3359232*t) (y:=1723960+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1723960+1679616*t) (y:=861980+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=861980+839808*t) (y:=430990+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=430990+419904*t) (y:=215495+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=215495+209952*t) (y:=323243+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=323243+314928*t) (y:=484865+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=484865+472392*t) (y:=727298+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=727298+708588*t) (y:=363649+354294*t) (by omega) (by omega))
      |>.trans (tO hp (x:=363649+354294*t) (y:=545474+531441*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=1090948+1062882*t) (y:=545474+531441*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=2181896+2125764*t) (y:=1090948+1062882*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=1454597+1417176*t) (y:=2181896+2125764*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=969731+944784*t) (y:=1454597+1417176*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=646487+629856*t) (y:=969731+944784*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=430991+419904*t) (y:=646487+629856*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=287327+279936*t) (y:=430991+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=191551+186624*t) (y:=287327+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=383102+373248*t) (y:=191551+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=255401+248832*t) (y:=383102+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=255401+248832*t) hc0 (by omega)).symm)).symm
theorem c54m2048_below0 (t : ℕ) : 28378+27648*t < 10+144*(2102+2048*t) ∧ (28378+27648*t) % 144 = 10 := by omega

/-- `k ≡ 310 mod 2048` (`k = 2358 + 2048 t`). -/
theorem c310m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (31834+27648*t)) :
    Q P (10+144*(2358+2048*t)) := by
  rw [target_iff hp, show 5+72*(2358+2048*t) = 169781+147456*t by ring,
    show 101+1458*(2358+2048*t) = 3438065+2985984*t by ring]
  exact ((tO hp (x:=169781+147456*t) (y:=254672+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=254672+221184*t) (y:=127336+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=127336+110592*t) (y:=63668+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=63668+55296*t) (y:=31834+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=3438065+2985984*t) (y:=5157098+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5157098+4478976*t) (y:=2578549+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2578549+2239488*t) (y:=3867824+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3867824+3359232*t) (y:=1933912+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1933912+1679616*t) (y:=966956+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=966956+839808*t) (y:=483478+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=483478+419904*t) (y:=241739+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=241739+209952*t) (y:=362609+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=362609+314928*t) (y:=543914+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=543914+472392*t) (y:=271957+236196*t) (by omega) (by omega))
      |>.trans (tO hp (x:=271957+236196*t) (y:=407936+354294*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=815872+708588*t) (y:=407936+354294*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=1631744+1417176*t) (y:=815872+708588*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=1087829+944784*t) (y:=1631744+1417176*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=725219+629856*t) (y:=1087829+944784*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=483479+419904*t) (y:=725219+629856*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=322319+279936*t) (y:=483479+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=214879+186624*t) (y:=322319+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=429758+373248*t) (y:=214879+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=286505+248832*t) (y:=429758+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=286505+248832*t) hc0 (by omega)).symm)).symm
theorem c310m2048_below0 (t : ℕ) : 31834+27648*t < 10+144*(2358+2048*t) ∧ (31834+27648*t) % 144 = 10 := by omega

/-- `k ≡ 790 mod 2048` (`k = 2838 + 2048 t`). -/
theorem c790m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (38314+27648*t)) :
    Q P (10+144*(2838+2048*t)) := by
  rw [target_iff hp, show 5+72*(2838+2048*t) = 204341+147456*t by ring,
    show 101+1458*(2838+2048*t) = 4137905+2985984*t by ring]
  exact ((tO hp (x:=204341+147456*t) (y:=306512+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=306512+221184*t) (y:=153256+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=153256+110592*t) (y:=76628+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=76628+55296*t) (y:=38314+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=4137905+2985984*t) (y:=6206858+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6206858+4478976*t) (y:=3103429+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3103429+2239488*t) (y:=4655144+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4655144+3359232*t) (y:=2327572+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2327572+1679616*t) (y:=1163786+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1163786+839808*t) (y:=581893+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=581893+419904*t) (y:=872840+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=872840+629856*t) (y:=436420+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=436420+314928*t) (y:=218210+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=218210+157464*t) (y:=109105+78732*t) (by omega) (by omega))
      |>.trans (tO hp (x:=109105+78732*t) (y:=163658+118098*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=327316+236196*t) (y:=163658+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=654632+472392*t) (y:=327316+236196*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=436421+314928*t) (y:=654632+472392*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=290947+209952*t) (y:=436421+314928*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=581894+419904*t) (y:=290947+209952*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=387929+279936*t) (y:=581894+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=258619+186624*t) (y:=387929+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=517238+373248*t) (y:=258619+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=344825+248832*t) (y:=517238+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=344825+248832*t) hc0 (by omega)).symm)).symm
theorem c790m2048_below0 (t : ℕ) : 38314+27648*t < 10+144*(2838+2048*t) ∧ (38314+27648*t) % 144 = 10 := by omega

/-- `k ≡ 1064 mod 2048` (`k = 3112 + 2048 t`). -/
theorem c1064m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (336106+221184*t)) :
    Q P (10+144*(3112+2048*t)) := by
  rw [target_iff hp, show 5+72*(3112+2048*t) = 224069+147456*t by ring,
    show 101+1458*(3112+2048*t) = 4537397+2985984*t by ring]
  exact ((tO hp (x:=224069+147456*t) (y:=336104+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=336104+221184*t) (y:=168052+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=168052+110592*t) (y:=84026+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=84026+55296*t) (y:=42013+27648*t) (by omega) (by omega))
      |>.trans (tO hp (x:=42013+27648*t) (y:=63020+41472*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=126040+82944*t) (y:=63020+41472*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=252080+165888*t) (y:=126040+82944*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=168053+110592*t) (y:=252080+165888*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=336106+221184*t) (y:=168053+110592*t) (by omega) (by omega)).symm)
      |>.trans (tG (y:=3024953+1990656*t) hc0 (by omega))
      |>.trans (tO hp (x:=3024953+1990656*t) (y:=4537430+2985984*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4537430+2985984*t) (y:=2268715+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2268715+1492992*t) (y:=3403073+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3403073+2239488*t) (y:=5104610+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5104610+3359232*t) (y:=2552305+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2552305+1679616*t) (y:=3828458+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3828458+2519424*t) (y:=1914229+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1914229+1259712*t) (y:=2871344+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2871344+1889568*t) (y:=1435672+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1435672+944784*t) (y:=717836+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=717836+472392*t) (y:=358918+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=358918+236196*t) (y:=179459+118098*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=119639+78732*t) (y:=179459+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=79759+52488*t) (y:=119639+78732*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=4537397+2985984*t) (y:=6806096+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6806096+4478976*t) (y:=3403048+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3403048+2239488*t) (y:=1701524+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1701524+1119744*t) (y:=850762+559872*t) (by omega) (by omega))
      |>.trans (tH hp (x:=850762+559872*t) (y:=425381+279936*t) (by omega) (by omega))
      |>.trans (tO hp (x:=425381+279936*t) (y:=638072+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=638072+419904*t) (y:=319036+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=319036+209952*t) (y:=159518+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=159518+104976*t) (y:=79759+52488*t) (by omega) (by omega))).symm
theorem c1064m2048_below0 (t : ℕ) : 336106+221184*t < 10+144*(3112+2048*t) ∧ (336106+221184*t) % 144 = 10 := by omega

/-- `k ≡ 1239 mod 2048` (`k = 3287 + 2048 t`): no gate needed. -/
theorem c1239m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(3287+2048*t)) := by
  rw [target_iff hp, show 5+72*(3287+2048*t) = 236669+147456*t by ring,
    show 101+1458*(3287+2048*t) = 4792547+2985984*t by ring]
  exact ((tO hp (x:=236669+147456*t) (y:=355004+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=355004+221184*t) (y:=177502+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=177502+110592*t) (y:=88751+55296*t) (by omega) (by omega))
      |>.trans (tO hp (x:=88751+55296*t) (y:=133127+82944*t) (by omega) (by omega))
      |>.trans (tO hp (x:=133127+82944*t) (y:=199691+124416*t) (by omega) (by omega))
      |>.trans (tO hp (x:=199691+124416*t) (y:=299537+186624*t) (by omega) (by omega))
      |>.trans (tO hp (x:=299537+186624*t) (y:=449306+279936*t) (by omega) (by omega))
      |>.trans (tH hp (x:=449306+279936*t) (y:=224653+139968*t) (by omega) (by omega))
      |>.trans (tO hp (x:=224653+139968*t) (y:=336980+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=336980+209952*t) (y:=168490+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=168490+104976*t) (y:=84245+52488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=84245+52488*t) (y:=126368+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=126368+78732*t) (y:=63184+39366*t) (by omega) (by omega))
      |>.trans (tH hp (x:=63184+39366*t) (y:=31592+19683*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=21061+13122*t) (y:=31592+19683*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=4792547+2985984*t) (y:=7188821+4478976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=7188821+4478976*t) (y:=10783232+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=10783232+6718464*t) (y:=5391616+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5391616+3359232*t) (y:=2695808+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2695808+1679616*t) (y:=1347904+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1347904+839808*t) (y:=673952+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=673952+419904*t) (y:=336976+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=336976+209952*t) (y:=168488+104976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=168488+104976*t) (y:=84244+52488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=84244+52488*t) (y:=42122+26244*t) (by omega) (by omega))
      |>.trans (tH hp (x:=42122+26244*t) (y:=21061+13122*t) (by omega) (by omega))).symm

/-- `k ≡ 1334 mod 2048` (`k = 3382 + 2048 t`). -/
theorem c1334m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (45658+27648*t)) :
    Q P (10+144*(3382+2048*t)) := by
  rw [target_iff hp, show 5+72*(3382+2048*t) = 243509+147456*t by ring,
    show 101+1458*(3382+2048*t) = 4931057+2985984*t by ring]
  exact ((tO hp (x:=243509+147456*t) (y:=365264+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=365264+221184*t) (y:=182632+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=182632+110592*t) (y:=91316+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=91316+55296*t) (y:=45658+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=4931057+2985984*t) (y:=7396586+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7396586+4478976*t) (y:=3698293+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3698293+2239488*t) (y:=5547440+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5547440+3359232*t) (y:=2773720+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2773720+1679616*t) (y:=1386860+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1386860+839808*t) (y:=693430+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=693430+419904*t) (y:=346715+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=346715+209952*t) (y:=520073+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=520073+314928*t) (y:=780110+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=780110+472392*t) (y:=390055+236196*t) (by omega) (by omega))
      |>.trans (tO hp (x:=390055+236196*t) (y:=585083+354294*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=1170166+708588*t) (y:=585083+354294*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=2340332+1417176*t) (y:=1170166+708588*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=1560221+944784*t) (y:=2340332+1417176*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=1040147+629856*t) (y:=1560221+944784*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=693431+419904*t) (y:=1040147+629856*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=462287+279936*t) (y:=693431+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=308191+186624*t) (y:=462287+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=616382+373248*t) (y:=308191+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=410921+248832*t) (y:=616382+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=410921+248832*t) hc0 (by omega)).symm)).symm
theorem c1334m2048_below0 (t : ℕ) : 45658+27648*t < 10+144*(3382+2048*t) ∧ (45658+27648*t) % 144 = 10 := by omega

/-- `k ≡ 1712 mod 2048` (`k = 3760 + 2048 t`). -/
theorem c1712m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (406090+221184*t)) :
    Q P (10+144*(3760+2048*t)) := by
  rw [target_iff hp, show 5+72*(3760+2048*t) = 270725+147456*t by ring,
    show 101+1458*(3760+2048*t) = 5482181+2985984*t by ring]
  exact ((tO hp (x:=270725+147456*t) (y:=406088+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=406088+221184*t) (y:=203044+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=203044+110592*t) (y:=101522+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=101522+55296*t) (y:=50761+27648*t) (by omega) (by omega))
      |>.trans (tO hp (x:=50761+27648*t) (y:=76142+41472*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=152284+82944*t) (y:=76142+41472*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=304568+165888*t) (y:=152284+82944*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=203045+110592*t) (y:=304568+165888*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=406090+221184*t) (y:=203045+110592*t) (by omega) (by omega)).symm)
      |>.trans (tG (y:=3654809+1990656*t) hc0 (by omega))
      |>.trans (tO hp (x:=3654809+1990656*t) (y:=5482214+2985984*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5482214+2985984*t) (y:=2741107+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2741107+1492992*t) (y:=4111661+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=4111661+2239488*t) (y:=6167492+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6167492+3359232*t) (y:=3083746+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3083746+1679616*t) (y:=1541873+839808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1541873+839808*t) (y:=2312810+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2312810+1259712*t) (y:=1156405+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1156405+629856*t) (y:=1734608+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1734608+944784*t) (y:=867304+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=867304+472392*t) (y:=433652+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=433652+236196*t) (y:=216826+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=216826+118098*t) (y:=108413+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=72275+39366*t) (y:=108413+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=5482181+2985984*t) (y:=8223272+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=8223272+4478976*t) (y:=4111636+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4111636+2239488*t) (y:=2055818+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2055818+1119744*t) (y:=1027909+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1027909+559872*t) (y:=1541864+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1541864+839808*t) (y:=770932+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=770932+419904*t) (y:=385466+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=385466+209952*t) (y:=192733+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=192733+104976*t) (y:=289100+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=289100+157464*t) (y:=144550+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=144550+78732*t) (y:=72275+39366*t) (by omega) (by omega))).symm
theorem c1712m2048_below0 (t : ℕ) : 406090+221184*t < 10+144*(3760+2048*t) ∧ (406090+221184*t) % 144 = 10 := by omega

/-- `k ≡ 1814 mod 2048` (`k = 3862 + 2048 t`). -/
theorem c1814m2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (hc0 : Q P (52138+27648*t)) :
    Q P (10+144*(3862+2048*t)) := by
  rw [target_iff hp, show 5+72*(3862+2048*t) = 278069+147456*t by ring,
    show 101+1458*(3862+2048*t) = 5630897+2985984*t by ring]
  exact ((tO hp (x:=278069+147456*t) (y:=417104+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=417104+221184*t) (y:=208552+110592*t) (by omega) (by omega))
      |>.trans (tH hp (x:=208552+110592*t) (y:=104276+55296*t) (by omega) (by omega))
      |>.trans (tH hp (x:=104276+55296*t) (y:=52138+27648*t) (by omega) (by omega))).trans
    ((tO hp (x:=5630897+2985984*t) (y:=8446346+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=8446346+4478976*t) (y:=4223173+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=4223173+2239488*t) (y:=6334760+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6334760+3359232*t) (y:=3167380+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3167380+1679616*t) (y:=1583690+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1583690+839808*t) (y:=791845+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=791845+419904*t) (y:=1187768+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1187768+629856*t) (y:=593884+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=593884+314928*t) (y:=296942+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=296942+157464*t) (y:=148471+78732*t) (by omega) (by omega))
      |>.trans (tO hp (x:=148471+78732*t) (y:=222707+118098*t) (by omega) (by omega))
      |>.trans ((tH hp (x:=445414+236196*t) (y:=222707+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=890828+472392*t) (y:=445414+236196*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=593885+314928*t) (y:=890828+472392*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=395923+209952*t) (y:=593885+314928*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=791846+419904*t) (y:=395923+209952*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=527897+279936*t) (y:=791846+419904*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=351931+186624*t) (y:=527897+279936*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=703862+373248*t) (y:=351931+186624*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=469241+248832*t) (y:=703862+373248*t) (by omega) (by omega)).symm)
      |>.trans ((tG (y:=469241+248832*t) hc0 (by omega)).symm)).symm
theorem c1814m2048_below0 (t : ℕ) : 52138+27648*t < 10+144*(3862+2048*t) ∧ (52138+27648*t) % 144 = 10 := by omega

end CollatzConjecture.Return214Cylinders

#print axioms CollatzConjecture.Return214Cylinders.c182m512
#print axioms CollatzConjecture.Return214Cylinders.c1239m2048
#print axioms CollatzConjecture.Return214Cylinders.c1814m2048
