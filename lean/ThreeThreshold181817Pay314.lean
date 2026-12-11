import Collatz.Community.Ledger.ThreeThreshold181817Pay224303
import Collatz.Community.Ledger.SevenHeightLinks314

/-! Pays row 314 heights 17-19 of ThreeThreshold181817Rank with the link theorems
of SevenHeightLinks314 (n-89a5c4d46a). With ThreeThreshold181817Pay224303 all
seven raised families are paid at the unchanged cap 2^21. Remaining: the three
lower callbacks (224 below 2^18, 303 below 2^18, 314 below 2^17 outside
companion61 and seed). -/
namespace CollatzConjecture.T181817Pay314
open TriplingNineStackedThree ThreeOriginalPrices T181817Rank T181817Pay

set_option maxHeartbeats 400000 in
private theorem mid314_h19 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (H : ℕ)
    (h1 : 2^19 ∣ 46+162*H) (h2 : ¬2^20 ∣ 46+162*H)
    (WB0 : T181817Rank.W (82+288*H)=2097152*(82+288*H))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (82+288*H)) :
    P (82+288*H)↔P (9*(82+288*H)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller314_h19 H h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (39560679604+48922361856*k) ↔ P (9*(39560679604+48922361856*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 39560679604+48922361856*k=244+288*(137363470+169869312*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (4945084948+6115295232*k) ↔ P (9*(4945084948+6115295232*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 4945084948+6115295232*k=244+288*(17170433+21233664*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (26373784978+32614907904*k) ↔ P (9*(26373784978+32614907904*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 26373784978+32614907904*k=82+288*(91575642+113246208*k) by ring]
    have lo : ¬2^17 ∣ 46+162*(91575642+113246208*k) := by
      rw [show (2:ℕ)^17=131072 by norm_num]; omega
    have two : ¬(4 ∣ 46+162*(91575642+113246208*k) ∧ ¬8 ∣ 46+162*(91575642+113246208*k)) :=
      fun hh => absurd hh.1 (by omega)
    exact pay314 (h:=91575642+113246208*k) WB lo two (by omega)
  have q4 : P (824180779+1019215872*k) ↔ P (9*(824180779+1019215872*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 824180779+1019215872*k=91+144*(5723477+7077888*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q5 : P (8791261300+10871635968*k) ↔ P (9*(8791261300+10871635968*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 8791261300+10871635968*k=244+288*(30525212+37748736*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q6 : P (3296722987+4076863488*k) ↔ P (9*(3296722987+4076863488*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 3296722987+4076863488*k=91+144*(22893909+28311552*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link314_h19 hp k q1 q2 q3 q4 q5 q6

set_option maxHeartbeats 400000 in
private theorem mid314_h18 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (H : ℕ)
    (h1 : 2^18 ∣ 46+162*H) (h2 : ¬2^19 ∣ 46+162*H)
    (WB0 : T181817Rank.W (82+288*H)=2097152*(82+288*H))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (82+288*H)) :
    P (82+288*H)↔P (9*(82+288*H)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller314_h18 H h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (7650416404+65229815808*k) ↔ P (9*(7650416404+65229815808*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 7650416404+65229815808*k=244+288*(26563945+226492416*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (15300832843+130459631616*k) ↔ P (9*(15300832843+130459631616*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 15300832843+130459631616*k=91+144*(106255783+905969664*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (637534324+5435817984*k) ↔ P (9*(637534324+5435817984*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 637534324+5435817984*k=244+288*(2213660+18874368*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q4 : P (239075371+2038431744*k) ↔ P (9*(239075371+2038431744*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 239075371+2038431744*k=91+144*(1660245+14155776*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link314_h18 hp k q1 q2 q3 q4

set_option maxHeartbeats 400000 in
private theorem mid314_h17 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (H : ℕ)
    (h1 : 2^17 ∣ 46+162*H) (h2 : ¬2^18 ∣ 46+162*H)
    (WB0 : T181817Rank.W (82+288*H)=2097152*(82+288*H))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (82+288*H)) :
    P (82+288*H)↔P (9*(82+288*H)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller314_h17 H h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (95831472340+130459631616*k) ↔ P (9*(95831472340+130459631616*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 95831472340+130459631616*k=244+288*(332748167+452984832*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (15971912020+21743271936*k) ↔ P (9*(15971912020+21743271936*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 15971912020+21743271936*k=244+288*(55458027+75497472*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (124780555+169869312*k) ↔ P (9*(124780555+169869312*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 124780555+169869312*k=91+144*(866531+1179648*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q4 : P (23957865874+32614907904*k) ↔ P (9*(23957865874+32614907904*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 23957865874+32614907904*k=82+288*(83187034+113246208*k) by ring]
    have lo : ¬2^17 ∣ 46+162*(83187034+113246208*k) := by
      rw [show (2:ℕ)^17=131072 by norm_num]; omega
    have two : ¬(4 ∣ 46+162*(83187034+113246208*k) ∧ ¬8 ∣ 46+162*(83187034+113246208*k)) :=
      fun hh => absurd hh.1 (by omega)
    exact pay314 (h:=83187034+113246208*k) WB lo two (by omega)
  have q5 : P (748683307+1019215872*k) ↔ P (9*(748683307+1019215872*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 748683307+1019215872*k=91+144*(5199189+7077888*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link314_h17 hp k q1 q2 q3 q4 q5

/-- Row 314 heights 17-19 are paid at T181817Rank.W. -/
theorem mid314 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (H : ℕ)
    (h1 : 2^17 ∣ 46+162*H) (h2 : ¬2^20 ∣ 46+162*H)
    (bl : TriplingAgreementBelowWith T181817Rank.W P (82+288*H)) :
    P (82+288*H)↔P (9*(82+288*H)-1) := by
  have WB := full314 H h1
  by_cases a19 : 2^19 ∣ 46+162*H
  · exact mid314_h19 hp H a19 h2 WB bl
  by_cases a18 : 2^18 ∣ 46+162*H
  · exact mid314_h18 hp H a18 a19 WB bl
  exact mid314_h17 hp H h1 a18 WB bl

/-- Criterion at the 18/18/17 rank with all seven raised families paid
(224 height 18, 303 heights 18-20, 314 heights 17-19). Only the three lower
callbacks remain. -/
theorem residue_agreement_iff_remaining
    {P : ℕ→Prop} (hp : ∀n : ℕ,P n↔P (shortcutStep n)) :
    (∀n : ℕ,0<n→n%9=1→(P n↔P (9*n-1))) ↔
    ((∀k : ℕ,¬2^18 ∣ 56+72*k →
        TriplingAgreementBelowWith T181817Rank.W P (244+288*k) →
        (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀i : ℕ,¬2^18 ∣ 272+432*i →
        TriplingAgreementBelowWith T181817Rank.W P (91+144*i) →
        (P (91+144*i)↔P (9*(91+144*i)-1))) ∧
     (∀h : ℕ,¬((2^17 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith T181817Rank.W P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1)))) := by
  rw [T181817Pay.residue_agreement_iff_remaining hp]
  constructor
  · rintro ⟨_,b,c,d⟩
    exact ⟨b,c,d⟩
  · rintro ⟨b,c,d⟩
    exact ⟨fun H h1 h2 bl => mid314 hp H h1 h2 bl,b,c,d⟩

end CollatzConjecture.T181817Pay314

#print axioms CollatzConjecture.T181817Pay314.residue_agreement_iff_remaining
