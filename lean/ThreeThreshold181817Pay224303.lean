import Collatz.Community.Ledger.ThreeThreshold181817Rank
import Collatz.Community.Ledger.SevenHeightLinks

/-! Pays the raised families 224 height 18 and 303 heights 18-20 of
ThreeThreshold181817Rank with the link theorems of SevenHeightLinks (n-89a5c4d46a).
Every helper is a low Bottom parent priced by residueRank and strictly below its
actual caller at W. What remains: 314 heights 17-19 (links not yet landed) and
the three lower callbacks. -/
namespace CollatzConjecture.T181817Pay
open TriplingNineStackedThree ThreeOriginalPrices T181817Rank

theorem pay224 {B K : ℕ} (WB : T181817Rank.W B=2097152*B) (lo : ¬2^18 ∣ 56+72*K)
    (hb : 128*(244+288*K) < 2097152*B) : T181817Rank.W (244+288*K) < T181817Rank.W B := by
  have q : (244+288*K)/288=K := by omega
  rw [WB,price_residue (x:=244+288*K) (Or.inl (by omega)) (fun _ => by rw [q]; exact lo)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    (by rintro ⟨h,_,_⟩; omega),residueRank_224]
  split <;> omega

theorem pay303 {B i : ℕ} (WB : T181817Rank.W B=2097152*B) (lo : ¬2^18 ∣ 272+432*i)
    (hb : 122*(91+144*i) < 2097152*B) : T181817Rank.W (91+144*i) < T181817Rank.W B := by
  rw [WB,price_residue (x:=91+144*i) (Or.inr (Or.inl (by omega)))
    (fun h => absurd h (by omega))
    (fun _ => by rw [show 3*(91+144*i)-1=272+432*i by omega]; exact lo)
    (fun h => absurd h (by omega)) (by rintro ⟨h,_,_⟩; omega),residueRank_303]
  split <;> omega

theorem pay314 {B h : ℕ} (WB : T181817Rank.W B=2097152*B) (lo : ¬2^17 ∣ 46+162*h)
    (two : ¬(4 ∣ 46+162*h ∧ ¬8 ∣ 46+162*h))
    (hb : 384*(82+288*h) < 2097152*B) : T181817Rank.W (82+288*h) < T181817Rank.W B := by
  have q : (82+288*h)/288=h := by omega
  rw [WB,price_residue (x:=82+288*h) (Or.inr (Or.inr (by omega)))
    (fun x => absurd x (by omega)) (fun x => absurd x (by omega))
    (fun _ => by rw [q]; exact lo)
    (by rintro ⟨_,a,b⟩; rw [q] at a b; exact two ⟨a,b⟩),residueRank_314]
  split <;> omega

/-- Row 224 height 18 is paid at T181817Rank.W. -/
theorem mid224 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (K : ℕ)
    (h1 : 2^18 ∣ 56+72*K) (h2 : ¬2^19 ∣ 56+72*K)
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (244+288*K)) :
    P (244+288*K)↔P (9*(244+288*K)-1) := by
  have WB0 := full224 K h1 (fun h => h2 ((Nat.pow_dvd_pow 2 (by norm_num)).trans h))
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller224_h18 K h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (92275156+150994944*k) ↔ P (9*(92275156+150994944*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 92275156+150994944*k=244+288*(320399+524288*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (53150495284+86973087744*k) ↔ P (9*(53150495284+86973087744*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 53150495284+86973087744*k=244+288*(184550330+301989888*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (5905592884+9663676416*k) ↔ P (9*(5905592884+9663676416*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 5905592884+9663676416*k=244+288*(20505530+33554432*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link224_h18 hp k q1 q2 q3

set_option maxHeartbeats 400000 in
private theorem mid303_h20 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (i : ℕ)
    (h1 : 2^20 ∣ 272+432*i) (h2 : ¬2^21 ∣ 272+432*i)
    (WB0 : T181817Rank.W (91+144*i)=2097152*(91+144*i))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (91+144*i)) :
    P (91+144*i)↔P (9*(91+144*i)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller303_h20 i h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (12381589684+16307453952*k) ↔ P (9*(12381589684+16307453952*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 12381589684+16307453952*k=244+288*(42991630+56623104*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (1547698708+2038431744*k) ↔ P (9*(1547698708+2038431744*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 1547698708+2038431744*k=244+288*(5373953+7077888*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (8254391698+10871635968*k) ↔ P (9*(8254391698+10871635968*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 8254391698+10871635968*k=82+288*(28661082+37748736*k) by ring]
    have lo : ¬2^17 ∣ 46+162*(28661082+37748736*k) := by
      rw [show (2:ℕ)^17=131072 by norm_num]; omega
    have two : ¬(4 ∣ 46+162*(28661082+37748736*k) ∧ ¬8 ∣ 46+162*(28661082+37748736*k)) :=
      fun hh => absurd hh.1 (by omega)
    exact pay314 (h:=28661082+37748736*k) WB lo two (by omega)
  have q4 : P (257949739+339738624*k) ↔ P (9*(257949739+339738624*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 257949739+339738624*k=91+144*(1791317+2359296*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link303_h20 hp k q1 q2 q3 q4

private theorem mid303_h19 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (i : ℕ)
    (h1 : 2^19 ∣ 272+432*i) (h2 : ¬2^20 ∣ 272+432*i)
    (WB0 : T181817Rank.W (91+144*i)=2097152*(91+144*i))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (91+144*i)) :
    P (91+144*i)↔P (9*(91+144*i)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller303_h19 i h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (402659092+21743271936*k) ↔ P (9*(402659092+21743271936*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 402659092+21743271936*k=244+288*(1398121+75497472*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (805318219+43486543872*k) ↔ P (9*(805318219+43486543872*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 805318219+43486543872*k=91+144*(5592487+301989888*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link303_h19 hp k q1 q2

private theorem mid303_h18 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (i : ℕ)
    (h1 : 2^18 ∣ 272+432*i) (h2 : ¬2^19 ∣ 272+432*i)
    (WB0 : T181817Rank.W (91+144*i)=2097152*(91+144*i))
    (bl0 : TriplingAgreementBelowWith T181817Rank.W P (91+144*i)) :
    P (91+144*i)↔P (9*(91+144*i)-1) := by
  obtain ⟨k,hk⟩ := SevenHeightLinks.caller303_h18 i h1 h2
  rw [hk] at WB0 bl0 ⊢
  have WB := WB0
  have bl := bl0
  have q1 : P (23353899220+43486543872*k) ↔ P (9*(23353899220+43486543872*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 23353899220+43486543872*k=244+288*(81089927+150994944*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q2 : P (3892316500+7247757312*k) ↔ P (9*(3892316500+7247757312*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 3892316500+7247757312*k=244+288*(13514987+25165824*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q3 : P (30408715+56623104*k) ↔ P (9*(30408715+56623104*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 30408715+56623104*k=91+144*(211171+393216*k) by ring]
    exact pay303 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q4 : P (1094713876+2038431744*k) ↔ P (9*(1094713876+2038431744*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 1094713876+2038431744*k=244+288*(3801089+7077888*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  have q5 : P (8757711028+16307453952*k) ↔ P (9*(8757711028+16307453952*k)-1) := by
    apply bl _ (by omega) (by omega)
    rw [show 8757711028+16307453952*k=244+288*(30408718+56623104*k) by ring]
    exact pay224 WB (by rw [show (2:ℕ)^18=262144 by norm_num]; omega) (by omega)
  exact SevenHeightLinks.link303_h18 hp k q1 q2 q3 q4 q5

/-- Row 303 heights 18-20 are paid at T181817Rank.W. -/
theorem mid303 {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (i : ℕ)
    (h1 : 2^18 ∣ 272+432*i) (h2 : ¬2^21 ∣ 272+432*i)
    (bl : TriplingAgreementBelowWith T181817Rank.W P (91+144*i)) :
    P (91+144*i)↔P (9*(91+144*i)-1) := by
  have WB := full303 i h1
  by_cases a20 : 2^20 ∣ 272+432*i
  · exact mid303_h20 hp i a20 h2 WB bl
  by_cases a19 : 2^19 ∣ 272+432*i
  · exact mid303_h19 hp i a19 a20 WB bl
  exact mid303_h18 hp i h1 a19 WB bl

/-- Criterion at T181817Rank.W with 224 height 18 and 303 heights 18-20 paid. Remaining:
314 heights 17-19 (at full-cap callers) and the three lower callbacks. -/
theorem residue_agreement_iff_remaining
    {P : ℕ→Prop} (hp : ∀n : ℕ,P n↔P (shortcutStep n)) :
    (∀n : ℕ,0<n→n%9=1→(P n↔P (9*n-1))) ↔
    ((∀h : ℕ,2^17 ∣ 46+162*h → ¬2^20 ∣ 46+162*h →
        TriplingAgreementBelowWith T181817Rank.W P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1))) ∧
     (∀k : ℕ,¬2^18 ∣ 56+72*k →
        TriplingAgreementBelowWith T181817Rank.W P (244+288*k) →
        (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀i : ℕ,¬2^18 ∣ 272+432*i →
        TriplingAgreementBelowWith T181817Rank.W P (91+144*i) →
        (P (91+144*i)↔P (9*(91+144*i)-1))) ∧
     (∀h : ℕ,¬((2^17 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith T181817Rank.W P (82+288*h) →
        (P (82+288*h)↔P (9*(82+288*h)-1)))) := by
  rw [T181817Rank.residue_agreement_iff_remaining hp]
  constructor
  · rintro ⟨_,_,a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨fun K h1 h2 bl => mid224 hp K h1 h2 bl,
      fun i h1 h2 bl => mid303 hp i h1 h2 bl,a,b,c,d⟩

end CollatzConjecture.T181817Pay

#print axioms CollatzConjecture.T181817Pay.residue_agreement_iff_remaining
