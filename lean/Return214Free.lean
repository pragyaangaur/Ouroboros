import Collatz.Community.Ledger.Return214Cylinders

/-!
# (2;1,4) comparison with no gate on five 2-adic cylinders of k

Each theorem `c<r>m8192` proves `Q P (10+144k)` outright for every `k ≡ r (mod 8192)`, with no
hypothesis at any other parent: the two arms of `target_iff` meet by plain Collatz moves. Together
with `Return214Cylinders.c1239m2048` this is every gate-free class mod 8192 at search depth 26
(part m-f3191c395625).
-/

namespace CollatzConjecture.Return214Free

open TriplingProfile214 (Q target_iff)
open Return214Cylinders (tO tH)

/-- `k ≡ 1076 mod 8192` (`k = 9268 + 8192 t`). -/
theorem c1076m8192 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(9268+8192*t)) := by
  rw [target_iff hp, show 5+72*(9268+8192*t) = 667301+589824*t by ring,
    show 101+1458*(9268+8192*t) = 13512845+11943936*t by ring]
  exact ((tO hp (x:=667301+589824*t) (y:=1000952+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1000952+884736*t) (y:=500476+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=500476+442368*t) (y:=250238+221184*t) (by omega) (by omega))
      |>.trans (tH hp (x:=250238+221184*t) (y:=125119+110592*t) (by omega) (by omega))
      |>.trans (tO hp (x:=125119+110592*t) (y:=187679+165888*t) (by omega) (by omega))
      |>.trans (tO hp (x:=187679+165888*t) (y:=281519+248832*t) (by omega) (by omega))
      |>.trans (tO hp (x:=281519+248832*t) (y:=422279+373248*t) (by omega) (by omega))
      |>.trans (tO hp (x:=422279+373248*t) (y:=633419+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=633419+559872*t) (y:=950129+839808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=950129+839808*t) (y:=1425194+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1425194+1259712*t) (y:=712597+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=712597+629856*t) (y:=1068896+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1068896+944784*t) (y:=534448+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=534448+472392*t) (y:=267224+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=267224+236196*t) (y:=133612+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=133612+118098*t) (y:=66806+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=44537+39366*t) (y:=66806+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=13512845+11943936*t) (y:=20269268+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=20269268+17915904*t) (y:=10134634+8957952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=10134634+8957952*t) (y:=5067317+4478976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=5067317+4478976*t) (y:=7600976+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7600976+6718464*t) (y:=3800488+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3800488+3359232*t) (y:=1900244+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1900244+1679616*t) (y:=950122+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=950122+839808*t) (y:=475061+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=475061+419904*t) (y:=712592+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=712592+629856*t) (y:=356296+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=356296+314928*t) (y:=178148+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=178148+157464*t) (y:=89074+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=89074+78732*t) (y:=44537+39366*t) (by omega) (by omega))).symm

/-- `k ≡ 2775 mod 8192` (`k = 10967 + 8192 t`). -/
theorem c2775m8192 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(10967+8192*t)) := by
  rw [target_iff hp, show 5+72*(10967+8192*t) = 789629+589824*t by ring,
    show 101+1458*(10967+8192*t) = 15989987+11943936*t by ring]
  exact ((tO hp (x:=789629+589824*t) (y:=1184444+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1184444+884736*t) (y:=592222+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=592222+442368*t) (y:=296111+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=296111+221184*t) (y:=444167+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=444167+331776*t) (y:=666251+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=666251+497664*t) (y:=999377+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=999377+746496*t) (y:=1499066+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1499066+1119744*t) (y:=749533+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=749533+559872*t) (y:=1124300+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1124300+839808*t) (y:=562150+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=562150+419904*t) (y:=281075+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=281075+209952*t) (y:=421613+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=421613+314928*t) (y:=632420+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=632420+472392*t) (y:=316210+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=316210+236196*t) (y:=158105+118098*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=105403+78732*t) (y:=158105+118098*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=15989987+11943936*t) (y:=23984981+17915904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=23984981+17915904*t) (y:=35977472+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=35977472+26873856*t) (y:=17988736+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=17988736+13436928*t) (y:=8994368+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=8994368+6718464*t) (y:=4497184+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4497184+3359232*t) (y:=2248592+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2248592+1679616*t) (y:=1124296+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1124296+839808*t) (y:=562148+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=562148+419904*t) (y:=281074+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=281074+209952*t) (y:=140537+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=140537+104976*t) (y:=210806+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=210806+157464*t) (y:=105403+78732*t) (by omega) (by omega))).symm

/-- `k ≡ 3799 mod 8192` (`k = 11991 + 8192 t`). -/
theorem c3799m8192 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(11991+8192*t)) := by
  rw [target_iff hp, show 5+72*(11991+8192*t) = 863357+589824*t by ring,
    show 101+1458*(11991+8192*t) = 17482979+11943936*t by ring]
  exact ((tO hp (x:=863357+589824*t) (y:=1295036+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1295036+884736*t) (y:=647518+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=647518+442368*t) (y:=323759+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=323759+221184*t) (y:=485639+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=485639+331776*t) (y:=728459+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=728459+497664*t) (y:=1092689+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1092689+746496*t) (y:=1639034+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1639034+1119744*t) (y:=819517+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=819517+559872*t) (y:=1229276+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1229276+839808*t) (y:=614638+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=614638+419904*t) (y:=307319+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=307319+209952*t) (y:=460979+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=460979+314928*t) (y:=691469+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=691469+472392*t) (y:=1037204+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1037204+708588*t) (y:=518602+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=518602+354294*t) (y:=259301+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=172867+118098*t) (y:=259301+177147*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=345734+236196*t) (y:=172867+118098*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=230489+157464*t) (y:=345734+236196*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=153659+104976*t) (y:=230489+157464*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=17482979+11943936*t) (y:=26224469+17915904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=26224469+17915904*t) (y:=39336704+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=39336704+26873856*t) (y:=19668352+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=19668352+13436928*t) (y:=9834176+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=9834176+6718464*t) (y:=4917088+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4917088+3359232*t) (y:=2458544+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2458544+1679616*t) (y:=1229272+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1229272+839808*t) (y:=614636+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=614636+419904*t) (y:=307318+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=307318+209952*t) (y:=153659+104976*t) (by omega) (by omega))).symm

/-- `k ≡ 6871 mod 8192` (`k = 15063 + 8192 t`). -/
theorem c6871m8192 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(15063+8192*t)) := by
  rw [target_iff hp, show 5+72*(15063+8192*t) = 1084541+589824*t by ring,
    show 101+1458*(15063+8192*t) = 21961955+11943936*t by ring]
  exact ((tO hp (x:=1084541+589824*t) (y:=1626812+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1626812+884736*t) (y:=813406+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=813406+442368*t) (y:=406703+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=406703+221184*t) (y:=610055+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=610055+331776*t) (y:=915083+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=915083+497664*t) (y:=1372625+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1372625+746496*t) (y:=2058938+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2058938+1119744*t) (y:=1029469+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1029469+559872*t) (y:=1544204+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1544204+839808*t) (y:=772102+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=772102+419904*t) (y:=386051+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=386051+209952*t) (y:=579077+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=579077+314928*t) (y:=868616+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=868616+472392*t) (y:=434308+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=434308+236196*t) (y:=217154+118098*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=144769+78732*t) (y:=217154+118098*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=21961955+11943936*t) (y:=32942933+17915904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=32942933+17915904*t) (y:=49414400+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=49414400+26873856*t) (y:=24707200+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=24707200+13436928*t) (y:=12353600+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=12353600+6718464*t) (y:=6176800+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6176800+3359232*t) (y:=3088400+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3088400+1679616*t) (y:=1544200+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1544200+839808*t) (y:=772100+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=772100+419904*t) (y:=386050+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=386050+209952*t) (y:=193025+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=193025+104976*t) (y:=289538+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=289538+157464*t) (y:=144769+78732*t) (by omega) (by omega))).symm

/-- `k ≡ 7639 mod 8192` (`k = 15831 + 8192 t`). -/
theorem c7639m8192 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(15831+8192*t)) := by
  rw [target_iff hp, show 5+72*(15831+8192*t) = 1139837+589824*t by ring,
    show 101+1458*(15831+8192*t) = 23081699+11943936*t by ring]
  exact ((tO hp (x:=1139837+589824*t) (y:=1709756+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1709756+884736*t) (y:=854878+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=854878+442368*t) (y:=427439+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=427439+221184*t) (y:=641159+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=641159+331776*t) (y:=961739+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=961739+497664*t) (y:=1442609+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1442609+746496*t) (y:=2163914+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2163914+1119744*t) (y:=1081957+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1081957+559872*t) (y:=1622936+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1622936+839808*t) (y:=811468+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=811468+419904*t) (y:=405734+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=405734+209952*t) (y:=202867+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=202867+104976*t) (y:=304301+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=304301+157464*t) (y:=456452+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=456452+236196*t) (y:=228226+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=228226+118098*t) (y:=114113+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=76075+39366*t) (y:=114113+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=23081699+11943936*t) (y:=34622549+17915904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=34622549+17915904*t) (y:=51933824+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=51933824+26873856*t) (y:=25966912+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=25966912+13436928*t) (y:=12983456+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=12983456+6718464*t) (y:=6491728+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6491728+3359232*t) (y:=3245864+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3245864+1679616*t) (y:=1622932+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1622932+839808*t) (y:=811466+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=811466+419904*t) (y:=405733+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=405733+209952*t) (y:=608600+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=608600+314928*t) (y:=304300+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=304300+157464*t) (y:=152150+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=152150+78732*t) (y:=76075+39366*t) (by omega) (by omega))).symm

end CollatzConjecture.Return214Free

#print axioms CollatzConjecture.Return214Free.c1076m8192
#print axioms CollatzConjecture.Return214Free.c7639m8192
