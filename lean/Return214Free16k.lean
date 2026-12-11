import Collatz.Community.Ledger.Return214Cylinders

/-!
# (2;1,4) comparison with no gate on twelve 2-adic cylinders of k

Each theorem `c<r>m16384` proves `Q P (10+144k)` outright for every `k ≡ r (mod 16384)`, with no
hypothesis at any other parent: the two arms of `target_iff` meet by plain Collatz moves. These are the
gate-free classes mod 32768 (depth 26, part m-f3191c395625) that pair up mod 16384 and are not
already covered by `Return214Cylinders.c1239m2048` or `Return214Free`.
-/

namespace CollatzConjecture.Return214Free16k

open TriplingProfile214 (Q target_iff)
open Return214Cylinders (tO tH)

theorem c343m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(16727+16384*t)) := by
  rw [target_iff hp, show 5+72*(16727+16384*t) = 1204349+1179648*t by ring,
    show 101+1458*(16727+16384*t) = 24388067+23887872*t by ring]
  exact ((tO hp (x:=1204349+1179648*t) (y:=1806524+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1806524+1769472*t) (y:=903262+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=903262+884736*t) (y:=451631+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=451631+442368*t) (y:=677447+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=677447+663552*t) (y:=1016171+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1016171+995328*t) (y:=1524257+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1524257+1492992*t) (y:=2286386+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2286386+2239488*t) (y:=1143193+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1143193+1119744*t) (y:=1714790+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1714790+1679616*t) (y:=857395+839808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=857395+839808*t) (y:=1286093+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1286093+1259712*t) (y:=1929140+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1929140+1889568*t) (y:=964570+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=964570+944784*t) (y:=482285+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=482285+472392*t) (y:=723428+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=723428+708588*t) (y:=361714+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=361714+354294*t) (y:=180857+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=120571+118098*t) (y:=180857+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=24388067+23887872*t) (y:=36582101+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=36582101+35831808*t) (y:=54873152+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=54873152+53747712*t) (y:=27436576+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=27436576+26873856*t) (y:=13718288+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=13718288+13436928*t) (y:=6859144+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6859144+6718464*t) (y:=3429572+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3429572+3359232*t) (y:=1714786+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1714786+1679616*t) (y:=857393+839808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=857393+839808*t) (y:=1286090+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1286090+1259712*t) (y:=643045+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=643045+629856*t) (y:=964568+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=964568+944784*t) (y:=482284+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=482284+472392*t) (y:=241142+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=241142+236196*t) (y:=120571+118098*t) (by omega) (by omega))).symm

theorem c1495m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(17879+16384*t)) := by
  rw [target_iff hp, show 5+72*(17879+16384*t) = 1287293+1179648*t by ring,
    show 101+1458*(17879+16384*t) = 26067683+23887872*t by ring]
  exact ((tO hp (x:=1287293+1179648*t) (y:=1930940+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1930940+1769472*t) (y:=965470+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=965470+884736*t) (y:=482735+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=482735+442368*t) (y:=724103+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=724103+663552*t) (y:=1086155+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1086155+995328*t) (y:=1629233+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1629233+1492992*t) (y:=2443850+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2443850+2239488*t) (y:=1221925+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1221925+1119744*t) (y:=1832888+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1832888+1679616*t) (y:=916444+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=916444+839808*t) (y:=458222+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=458222+419904*t) (y:=229111+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=229111+209952*t) (y:=343667+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=343667+314928*t) (y:=515501+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=515501+472392*t) (y:=773252+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=773252+708588*t) (y:=386626+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=386626+354294*t) (y:=193313+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=128875+118098*t) (y:=193313+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=26067683+23887872*t) (y:=39101525+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=39101525+35831808*t) (y:=58652288+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=58652288+53747712*t) (y:=29326144+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=29326144+26873856*t) (y:=14663072+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=14663072+13436928*t) (y:=7331536+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7331536+6718464*t) (y:=3665768+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3665768+3359232*t) (y:=1832884+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1832884+1679616*t) (y:=916442+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=916442+839808*t) (y:=458221+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=458221+419904*t) (y:=687332+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=687332+629856*t) (y:=343666+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=343666+314928*t) (y:=171833+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=171833+157464*t) (y:=257750+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=257750+236196*t) (y:=128875+118098*t) (by omega) (by omega))).symm

theorem c1751m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(18135+16384*t)) := by
  rw [target_iff hp, show 5+72*(18135+16384*t) = 1305725+1179648*t by ring,
    show 101+1458*(18135+16384*t) = 26440931+23887872*t by ring]
  exact ((tO hp (x:=1305725+1179648*t) (y:=1958588+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1958588+1769472*t) (y:=979294+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=979294+884736*t) (y:=489647+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=489647+442368*t) (y:=734471+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=734471+663552*t) (y:=1101707+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1101707+995328*t) (y:=1652561+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1652561+1492992*t) (y:=2478842+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2478842+2239488*t) (y:=1239421+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1239421+1119744*t) (y:=1859132+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1859132+1679616*t) (y:=929566+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=929566+839808*t) (y:=464783+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=464783+419904*t) (y:=697175+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=697175+629856*t) (y:=1045763+944784*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1045763+944784*t) (y:=1568645+1417176*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1568645+1417176*t) (y:=2352968+2125764*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2352968+2125764*t) (y:=1176484+1062882*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1176484+1062882*t) (y:=588242+531441*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=392161+354294*t) (y:=588242+531441*t) (by omega) (by omega)).symm)
      |>.trans ((tH hp (x:=784322+708588*t) (y:=392161+354294*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=522881+472392*t) (y:=784322+708588*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=348587+314928*t) (y:=522881+472392*t) (by omega) (by omega)).symm)
      |>.trans ((tO hp (x:=232391+209952*t) (y:=348587+314928*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=26440931+23887872*t) (y:=39661397+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=39661397+35831808*t) (y:=59492096+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=59492096+53747712*t) (y:=29746048+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=29746048+26873856*t) (y:=14873024+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=14873024+13436928*t) (y:=7436512+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7436512+6718464*t) (y:=3718256+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3718256+3359232*t) (y:=1859128+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1859128+1679616*t) (y:=929564+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=929564+839808*t) (y:=464782+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=464782+419904*t) (y:=232391+209952*t) (by omega) (by omega))).symm

theorem c2740m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(19124+16384*t)) := by
  rw [target_iff hp, show 5+72*(19124+16384*t) = 1376933+1179648*t by ring,
    show 101+1458*(19124+16384*t) = 27882893+23887872*t by ring]
  exact ((tO hp (x:=1376933+1179648*t) (y:=2065400+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2065400+1769472*t) (y:=1032700+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1032700+884736*t) (y:=516350+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=516350+442368*t) (y:=258175+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=258175+221184*t) (y:=387263+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=387263+331776*t) (y:=580895+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=580895+497664*t) (y:=871343+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=871343+746496*t) (y:=1307015+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1307015+1119744*t) (y:=1960523+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1960523+1679616*t) (y:=2940785+2519424*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2940785+2519424*t) (y:=4411178+3779136*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4411178+3779136*t) (y:=2205589+1889568*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2205589+1889568*t) (y:=3308384+2834352*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3308384+2834352*t) (y:=1654192+1417176*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1654192+1417176*t) (y:=827096+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=827096+708588*t) (y:=413548+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=413548+354294*t) (y:=206774+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=137849+118098*t) (y:=206774+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=27882893+23887872*t) (y:=41824340+35831808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=41824340+35831808*t) (y:=20912170+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=20912170+17915904*t) (y:=10456085+8957952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=10456085+8957952*t) (y:=15684128+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=15684128+13436928*t) (y:=7842064+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7842064+6718464*t) (y:=3921032+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3921032+3359232*t) (y:=1960516+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1960516+1679616*t) (y:=980258+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=980258+839808*t) (y:=490129+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=490129+419904*t) (y:=735194+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=735194+629856*t) (y:=367597+314928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=367597+314928*t) (y:=551396+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=551396+472392*t) (y:=275698+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=275698+236196*t) (y:=137849+118098*t) (by omega) (by omega))).symm

theorem c3124m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(19508+16384*t)) := by
  rw [target_iff hp, show 5+72*(19508+16384*t) = 1404581+1179648*t by ring,
    show 101+1458*(19508+16384*t) = 28442765+23887872*t by ring]
  exact ((tO hp (x:=1404581+1179648*t) (y:=2106872+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2106872+1769472*t) (y:=1053436+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1053436+884736*t) (y:=526718+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=526718+442368*t) (y:=263359+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=263359+221184*t) (y:=395039+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=395039+331776*t) (y:=592559+497664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=592559+497664*t) (y:=888839+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=888839+746496*t) (y:=1333259+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1333259+1119744*t) (y:=1999889+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1999889+1679616*t) (y:=2999834+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2999834+2519424*t) (y:=1499917+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1499917+1259712*t) (y:=2249876+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2249876+1889568*t) (y:=1124938+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1124938+944784*t) (y:=562469+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=562469+472392*t) (y:=843704+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=843704+708588*t) (y:=421852+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=421852+354294*t) (y:=210926+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=140617+118098*t) (y:=210926+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=28442765+23887872*t) (y:=42664148+35831808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=42664148+35831808*t) (y:=21332074+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=21332074+17915904*t) (y:=10666037+8957952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=10666037+8957952*t) (y:=15999056+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=15999056+13436928*t) (y:=7999528+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7999528+6718464*t) (y:=3999764+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3999764+3359232*t) (y:=1999882+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1999882+1679616*t) (y:=999941+839808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=999941+839808*t) (y:=1499912+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1499912+1259712*t) (y:=749956+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=749956+629856*t) (y:=374978+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=374978+314928*t) (y:=187489+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=187489+157464*t) (y:=281234+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=281234+236196*t) (y:=140617+118098*t) (by omega) (by omega))).symm

theorem c6695m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(23079+16384*t)) := by
  rw [target_iff hp, show 5+72*(23079+16384*t) = 1661693+1179648*t by ring,
    show 101+1458*(23079+16384*t) = 33649283+23887872*t by ring]
  exact ((tO hp (x:=1661693+1179648*t) (y:=2492540+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2492540+1769472*t) (y:=1246270+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1246270+884736*t) (y:=623135+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=623135+442368*t) (y:=934703+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=934703+663552*t) (y:=1402055+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1402055+995328*t) (y:=2103083+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2103083+1492992*t) (y:=3154625+2239488*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3154625+2239488*t) (y:=4731938+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4731938+3359232*t) (y:=2365969+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2365969+1679616*t) (y:=3548954+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3548954+2519424*t) (y:=1774477+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1774477+1259712*t) (y:=2661716+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2661716+1889568*t) (y:=1330858+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1330858+944784*t) (y:=665429+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=665429+472392*t) (y:=998144+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=998144+708588*t) (y:=499072+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=499072+354294*t) (y:=249536+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=166357+118098*t) (y:=249536+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=33649283+23887872*t) (y:=50473925+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=50473925+35831808*t) (y:=75710888+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=75710888+53747712*t) (y:=37855444+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=37855444+26873856*t) (y:=18927722+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=18927722+13436928*t) (y:=9463861+6718464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=9463861+6718464*t) (y:=14195792+10077696*t) (by omega) (by omega))
      |>.trans (tH hp (x:=14195792+10077696*t) (y:=7097896+5038848*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7097896+5038848*t) (y:=3548948+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3548948+2519424*t) (y:=1774474+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1774474+1259712*t) (y:=887237+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=887237+629856*t) (y:=1330856+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1330856+944784*t) (y:=665428+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=665428+472392*t) (y:=332714+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=332714+236196*t) (y:=166357+118098*t) (by omega) (by omega))).symm

theorem c9016m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(25400+16384*t)) := by
  rw [target_iff hp, show 5+72*(25400+16384*t) = 1828805+1179648*t by ring,
    show 101+1458*(25400+16384*t) = 37033301+23887872*t by ring]
  exact ((tO hp (x:=1828805+1179648*t) (y:=2743208+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2743208+1769472*t) (y:=1371604+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1371604+884736*t) (y:=685802+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=685802+442368*t) (y:=342901+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=342901+221184*t) (y:=514352+331776*t) (by omega) (by omega))
      |>.trans (tH hp (x:=514352+331776*t) (y:=257176+165888*t) (by omega) (by omega))
      |>.trans (tH hp (x:=257176+165888*t) (y:=128588+82944*t) (by omega) (by omega))
      |>.trans (tH hp (x:=128588+82944*t) (y:=64294+41472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=64294+41472*t) (y:=32147+20736*t) (by omega) (by omega))
      |>.trans (tO hp (x:=32147+20736*t) (y:=48221+31104*t) (by omega) (by omega))
      |>.trans (tO hp (x:=48221+31104*t) (y:=72332+46656*t) (by omega) (by omega))
      |>.trans (tH hp (x:=72332+46656*t) (y:=36166+23328*t) (by omega) (by omega))
      |>.trans (tH hp (x:=36166+23328*t) (y:=18083+11664*t) (by omega) (by omega))
      |>.trans (tO hp (x:=18083+11664*t) (y:=27125+17496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=27125+17496*t) (y:=40688+26244*t) (by omega) (by omega))
      |>.trans (tH hp (x:=40688+26244*t) (y:=20344+13122*t) (by omega) (by omega))
      |>.trans (tH hp (x:=20344+13122*t) (y:=10172+6561*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=6781+4374*t) (y:=10172+6561*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=37033301+23887872*t) (y:=55549952+35831808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=55549952+35831808*t) (y:=27774976+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=27774976+17915904*t) (y:=13887488+8957952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=13887488+8957952*t) (y:=6943744+4478976*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6943744+4478976*t) (y:=3471872+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3471872+2239488*t) (y:=1735936+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1735936+1119744*t) (y:=867968+559872*t) (by omega) (by omega))
      |>.trans (tH hp (x:=867968+559872*t) (y:=433984+279936*t) (by omega) (by omega))
      |>.trans (tH hp (x:=433984+279936*t) (y:=216992+139968*t) (by omega) (by omega))
      |>.trans (tH hp (x:=216992+139968*t) (y:=108496+69984*t) (by omega) (by omega))
      |>.trans (tH hp (x:=108496+69984*t) (y:=54248+34992*t) (by omega) (by omega))
      |>.trans (tH hp (x:=54248+34992*t) (y:=27124+17496*t) (by omega) (by omega))
      |>.trans (tH hp (x:=27124+17496*t) (y:=13562+8748*t) (by omega) (by omega))
      |>.trans (tH hp (x:=13562+8748*t) (y:=6781+4374*t) (by omega) (by omega))).symm

theorem c13148m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(29532+16384*t)) := by
  rw [target_iff hp, show 5+72*(29532+16384*t) = 2126309+1179648*t by ring,
    show 101+1458*(29532+16384*t) = 43057757+23887872*t by ring]
  exact ((tO hp (x:=2126309+1179648*t) (y:=3189464+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3189464+1769472*t) (y:=1594732+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1594732+884736*t) (y:=797366+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=797366+442368*t) (y:=398683+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=398683+221184*t) (y:=598025+331776*t) (by omega) (by omega))
      |>.trans (tO hp (x:=598025+331776*t) (y:=897038+497664*t) (by omega) (by omega))
      |>.trans (tH hp (x:=897038+497664*t) (y:=448519+248832*t) (by omega) (by omega))
      |>.trans (tO hp (x:=448519+248832*t) (y:=672779+373248*t) (by omega) (by omega))
      |>.trans (tO hp (x:=672779+373248*t) (y:=1009169+559872*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1009169+559872*t) (y:=1513754+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1513754+839808*t) (y:=756877+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=756877+419904*t) (y:=1135316+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1135316+629856*t) (y:=567658+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=567658+314928*t) (y:=283829+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=283829+157464*t) (y:=425744+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=425744+236196*t) (y:=212872+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=212872+118098*t) (y:=106436+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=70957+39366*t) (y:=106436+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=43057757+23887872*t) (y:=64586636+35831808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=64586636+35831808*t) (y:=32293318+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=32293318+17915904*t) (y:=16146659+8957952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=16146659+8957952*t) (y:=24219989+13436928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=24219989+13436928*t) (y:=36329984+20155392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=36329984+20155392*t) (y:=18164992+10077696*t) (by omega) (by omega))
      |>.trans (tH hp (x:=18164992+10077696*t) (y:=9082496+5038848*t) (by omega) (by omega))
      |>.trans (tH hp (x:=9082496+5038848*t) (y:=4541248+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4541248+2519424*t) (y:=2270624+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2270624+1259712*t) (y:=1135312+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1135312+629856*t) (y:=567656+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=567656+314928*t) (y:=283828+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=283828+157464*t) (y:=141914+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=141914+78732*t) (y:=70957+39366*t) (by omega) (by omega))).symm

theorem c13335m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(29719+16384*t)) := by
  rw [target_iff hp, show 5+72*(29719+16384*t) = 2139773+1179648*t by ring,
    show 101+1458*(29719+16384*t) = 43330403+23887872*t by ring]
  exact ((tO hp (x:=2139773+1179648*t) (y:=3209660+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3209660+1769472*t) (y:=1604830+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1604830+884736*t) (y:=802415+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=802415+442368*t) (y:=1203623+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1203623+663552*t) (y:=1805435+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1805435+995328*t) (y:=2708153+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2708153+1492992*t) (y:=4062230+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4062230+2239488*t) (y:=2031115+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2031115+1119744*t) (y:=3046673+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3046673+1679616*t) (y:=4570010+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4570010+2519424*t) (y:=2285005+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2285005+1259712*t) (y:=3427508+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3427508+1889568*t) (y:=1713754+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1713754+944784*t) (y:=856877+472392*t) (by omega) (by omega))
      |>.trans (tO hp (x:=856877+472392*t) (y:=1285316+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1285316+708588*t) (y:=642658+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=642658+354294*t) (y:=321329+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=214219+118098*t) (y:=321329+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=43330403+23887872*t) (y:=64995605+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=64995605+35831808*t) (y:=97493408+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=97493408+53747712*t) (y:=48746704+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=48746704+26873856*t) (y:=24373352+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=24373352+13436928*t) (y:=12186676+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=12186676+6718464*t) (y:=6093338+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6093338+3359232*t) (y:=3046669+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3046669+1679616*t) (y:=4570004+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4570004+2519424*t) (y:=2285002+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2285002+1259712*t) (y:=1142501+629856*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1142501+629856*t) (y:=1713752+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1713752+944784*t) (y:=856876+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=856876+472392*t) (y:=428438+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=428438+236196*t) (y:=214219+118098*t) (by omega) (by omega))).symm

theorem c14719m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(31103+16384*t)) := by
  rw [target_iff hp, show 5+72*(31103+16384*t) = 2239421+1179648*t by ring,
    show 101+1458*(31103+16384*t) = 45348275+23887872*t by ring]
  exact ((tO hp (x:=2239421+1179648*t) (y:=3359132+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3359132+1769472*t) (y:=1679566+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1679566+884736*t) (y:=839783+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=839783+442368*t) (y:=1259675+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1259675+663552*t) (y:=1889513+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1889513+995328*t) (y:=2834270+1492992*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2834270+1492992*t) (y:=1417135+746496*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1417135+746496*t) (y:=2125703+1119744*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2125703+1119744*t) (y:=3188555+1679616*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3188555+1679616*t) (y:=4782833+2519424*t) (by omega) (by omega))
      |>.trans (tO hp (x:=4782833+2519424*t) (y:=7174250+3779136*t) (by omega) (by omega))
      |>.trans (tH hp (x:=7174250+3779136*t) (y:=3587125+1889568*t) (by omega) (by omega))
      |>.trans (tO hp (x:=3587125+1889568*t) (y:=5380688+2834352*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5380688+2834352*t) (y:=2690344+1417176*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2690344+1417176*t) (y:=1345172+708588*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1345172+708588*t) (y:=672586+354294*t) (by omega) (by omega))
      |>.trans (tH hp (x:=672586+354294*t) (y:=336293+177147*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=224195+118098*t) (y:=336293+177147*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=45348275+23887872*t) (y:=68022413+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=68022413+35831808*t) (y:=102033620+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=102033620+53747712*t) (y:=51016810+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=51016810+26873856*t) (y:=25508405+13436928*t) (by omega) (by omega))
      |>.trans (tO hp (x:=25508405+13436928*t) (y:=38262608+20155392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=38262608+20155392*t) (y:=19131304+10077696*t) (by omega) (by omega))
      |>.trans (tH hp (x:=19131304+10077696*t) (y:=9565652+5038848*t) (by omega) (by omega))
      |>.trans (tH hp (x:=9565652+5038848*t) (y:=4782826+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4782826+2519424*t) (y:=2391413+1259712*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2391413+1259712*t) (y:=3587120+1889568*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3587120+1889568*t) (y:=1793560+944784*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1793560+944784*t) (y:=896780+472392*t) (by omega) (by omega))
      |>.trans (tH hp (x:=896780+472392*t) (y:=448390+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=448390+236196*t) (y:=224195+118098*t) (by omega) (by omega))).symm

theorem c14896m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(31280+16384*t)) := by
  rw [target_iff hp, show 5+72*(31280+16384*t) = 2252165+1179648*t by ring,
    show 101+1458*(31280+16384*t) = 45606341+23887872*t by ring]
  exact ((tO hp (x:=2252165+1179648*t) (y:=3378248+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3378248+1769472*t) (y:=1689124+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1689124+884736*t) (y:=844562+442368*t) (by omega) (by omega))
      |>.trans (tH hp (x:=844562+442368*t) (y:=422281+221184*t) (by omega) (by omega))
      |>.trans (tO hp (x:=422281+221184*t) (y:=633422+331776*t) (by omega) (by omega))
      |>.trans (tH hp (x:=633422+331776*t) (y:=316711+165888*t) (by omega) (by omega))
      |>.trans (tO hp (x:=316711+165888*t) (y:=475067+248832*t) (by omega) (by omega))
      |>.trans (tO hp (x:=475067+248832*t) (y:=712601+373248*t) (by omega) (by omega))
      |>.trans (tO hp (x:=712601+373248*t) (y:=1068902+559872*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1068902+559872*t) (y:=534451+279936*t) (by omega) (by omega))
      |>.trans (tO hp (x:=534451+279936*t) (y:=801677+419904*t) (by omega) (by omega))
      |>.trans (tO hp (x:=801677+419904*t) (y:=1202516+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1202516+629856*t) (y:=601258+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=601258+314928*t) (y:=300629+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=300629+157464*t) (y:=450944+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=450944+236196*t) (y:=225472+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=225472+118098*t) (y:=112736+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=75157+39366*t) (y:=112736+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=45606341+23887872*t) (y:=68409512+35831808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=68409512+35831808*t) (y:=34204756+17915904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=34204756+17915904*t) (y:=17102378+8957952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=17102378+8957952*t) (y:=8551189+4478976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=8551189+4478976*t) (y:=12826784+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=12826784+6718464*t) (y:=6413392+3359232*t) (by omega) (by omega))
      |>.trans (tH hp (x:=6413392+3359232*t) (y:=3206696+1679616*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3206696+1679616*t) (y:=1603348+839808*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1603348+839808*t) (y:=801674+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=801674+419904*t) (y:=400837+209952*t) (by omega) (by omega))
      |>.trans (tO hp (x:=400837+209952*t) (y:=601256+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=601256+314928*t) (y:=300628+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=300628+157464*t) (y:=150314+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=150314+78732*t) (y:=75157+39366*t) (by omega) (by omega))).symm

theorem c16247m16384 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(32631+16384*t)) := by
  rw [target_iff hp, show 5+72*(32631+16384*t) = 2349437+1179648*t by ring,
    show 101+1458*(32631+16384*t) = 47576099+23887872*t by ring]
  exact ((tO hp (x:=2349437+1179648*t) (y:=3524156+1769472*t) (by omega) (by omega))
      |>.trans (tH hp (x:=3524156+1769472*t) (y:=1762078+884736*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1762078+884736*t) (y:=881039+442368*t) (by omega) (by omega))
      |>.trans (tO hp (x:=881039+442368*t) (y:=1321559+663552*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1321559+663552*t) (y:=1982339+995328*t) (by omega) (by omega))
      |>.trans (tO hp (x:=1982339+995328*t) (y:=2973509+1492992*t) (by omega) (by omega))
      |>.trans (tO hp (x:=2973509+1492992*t) (y:=4460264+2239488*t) (by omega) (by omega))
      |>.trans (tH hp (x:=4460264+2239488*t) (y:=2230132+1119744*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2230132+1119744*t) (y:=1115066+559872*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1115066+559872*t) (y:=557533+279936*t) (by omega) (by omega))
      |>.trans (tO hp (x:=557533+279936*t) (y:=836300+419904*t) (by omega) (by omega))
      |>.trans (tH hp (x:=836300+419904*t) (y:=418150+209952*t) (by omega) (by omega))
      |>.trans (tH hp (x:=418150+209952*t) (y:=209075+104976*t) (by omega) (by omega))
      |>.trans (tO hp (x:=209075+104976*t) (y:=313613+157464*t) (by omega) (by omega))
      |>.trans (tO hp (x:=313613+157464*t) (y:=470420+236196*t) (by omega) (by omega))
      |>.trans (tH hp (x:=470420+236196*t) (y:=235210+118098*t) (by omega) (by omega))
      |>.trans (tH hp (x:=235210+118098*t) (y:=117605+59049*t) (by omega) (by omega))
      |>.trans ((tO hp (x:=78403+39366*t) (y:=117605+59049*t) (by omega) (by omega)).symm)).trans
    ((tO hp (x:=47576099+23887872*t) (y:=71364149+35831808*t) (by omega) (by omega))
      |>.trans (tO hp (x:=71364149+35831808*t) (y:=107046224+53747712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=107046224+53747712*t) (y:=53523112+26873856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=53523112+26873856*t) (y:=26761556+13436928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=26761556+13436928*t) (y:=13380778+6718464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=13380778+6718464*t) (y:=6690389+3359232*t) (by omega) (by omega))
      |>.trans (tO hp (x:=6690389+3359232*t) (y:=10035584+5038848*t) (by omega) (by omega))
      |>.trans (tH hp (x:=10035584+5038848*t) (y:=5017792+2519424*t) (by omega) (by omega))
      |>.trans (tH hp (x:=5017792+2519424*t) (y:=2508896+1259712*t) (by omega) (by omega))
      |>.trans (tH hp (x:=2508896+1259712*t) (y:=1254448+629856*t) (by omega) (by omega))
      |>.trans (tH hp (x:=1254448+629856*t) (y:=627224+314928*t) (by omega) (by omega))
      |>.trans (tH hp (x:=627224+314928*t) (y:=313612+157464*t) (by omega) (by omega))
      |>.trans (tH hp (x:=313612+157464*t) (y:=156806+78732*t) (by omega) (by omega))
      |>.trans (tH hp (x:=156806+78732*t) (y:=78403+39366*t) (by omega) (by omega))).symm

end CollatzConjecture.Return214Free16k

#print axioms CollatzConjecture.Return214Free16k.c343m16384
#print axioms CollatzConjecture.Return214Free16k.c16247m16384
