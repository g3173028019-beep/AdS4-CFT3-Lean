import AdS4CFT3.MellinOddKKFifthCompleteMatch
import AdS4CFT3.MellinOddKKChargeSignBands
/-!
# Signed three-mode mixing after shifting the even-spin window by two

The actual normalized 3×3 determinant is positive through odd p=55,
negative on 57≤p≤2643, and positive from 2645. The shifted window
samples a fifth-diagonal primary missed by the earlier 3×3 diagnostic.
All three sign intervals are polynomial certificates, not a shell scan;
positive diagonal products are removed independently from each row.
-/
namespace AdS4CFT3.MellinOddKKFifthAngularSignBands
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKThreeChannelDeterminant (det diag discriminant horner)
open MellinOddKKChargeSignBands (hom)
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

def view (p:ℚ) (i j:ℕ):ℚ:=table p (i+0) (j+1)
def measured (p:ℚ):ℚ:=discriminant (fun i j=>spectrum p (i+0) (j+1))

theorem physical {p:ℚ} (hp:1<p):measured p=discriminant (view p) :=by
  have value (i j:ℕ) (u:i≤2) (v:j≤2):spectrum p (i+0) (j+1)=view p i j:=
    MellinOddKKFifthCompleteMatch.complete hp (by omega)
  simp only [measured,discriminant,det,diag,value 0 0 (by decide) (by decide),value 0 1 (by decide) (by decide),value 0 2 (by decide) (by decide),value 1 0 (by decide) (by decide),value 1 1 (by decide) (by decide),value 1 2 (by decide) (by decide),value 2 0 (by decide) (by decide),value 2 1 (by decide) (by decide),value 2 2 (by decide) (by decide)]

def coeff:List ℤ:=[32881930398626400,46942185729268620,29534818786672254,10813338847288550,2555595725720070,407673995031875,44414846122585,3247861313453,149942964364,3639347723,8587525,-1514422,-20580,8]
def num (p:ℚ):ℚ:=horner coeff p
def den (p:ℚ):ℚ:=91*(p+5)*(p+7)*(p+8)*(p+11)*(p+12)*(p+14)*(2*p+11)*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19)^2*(11*p+82)*(255*p^3+6358*p^2+47360*p+91488)
def low:List ℤ:=[32881930398626400,3009285310291917300,122889459982093716750,2961644712135403999100,46881357148035305043500,512663637792468876262175,3960182411179774818510725,21681492907197720982079750,82974454961195959720601075,214454534382086849646170375,350379143165165940146405150,318204878570725307375080925,118524784498129869011140500,1366171024142275090409475]
def middle:List ℤ:=[3843194518021909436572095,9103853725084542615503143041,3558619629333726624651114907398,675688226855410647310582831555674,78291443227619806260218528181537969,6084568149127083042408558901294806159,331755471099636963643942489443415306068,12926831392955833183894767842620781186796,359610960374675187068358303637024822146417,6995161211714765309342040163647649110411471,90573055728814778334138362937320458796680902,702288079804486373450169481174788521795565210,2469621300266393471796027047255047607333445375,878856018518383199232727657553808473282625]
def high:List ℤ:=[1039638133965245393907889132986509814438525,967951644095972701551163279810535174070405,4370358196852496878812302758020444450129,9059871444034856369031647125801188525,11387581681644317860126635820735695,9663146605897812100691311224900,5831478657312296391127878930,2566166467411192352431893,829675745624251479754,195598370399918723,32791649896435,3710795978,254500,8]

theorem den_pos {p:ℚ} (hp:0<p):0<den p:=by unfold den;positivity

theorem diagonal_pos {p:ℚ} (hp:1<p):0<diag (view p) :=by
  have h:0<p:=by linarith
  have h₁:0<p-1:=sub_pos.mpr hp
  norm_num [diag,view,table,MellinOddKKFourthTriangle.table,MellinOddKKTriangularReplay.proposed,MellinOddKKThirdEdgeShape.thirdPrimary,MellinOddKKFourthTriangle.spin6,MellinOddKKFourthTriangle.spin4,MellinOddKKFourthTriangle.spin2,MellinOddKKFifthTriangle.spin6,MellinOddKKFifthTriangle.spin4] <;> positivity

theorem rational {p:ℚ} (hp:1<p):measured p=128*num p/den p :=by
  have h:0<p:=by linarith
  have h₁:0<p-1:=sub_pos.mpr hp
  rw [physical hp];unfold discriminant
  apply (div_eq_div_iff (diagonal_pos hp).ne' (den_pos h).ne').2
  norm_num [det,diag,view,table,MellinOddKKFourthTriangle.table,MellinOddKKTriangularReplay.proposed,MellinOddKKThirdEdgeShape.thirdPrimary,MellinOddKKFourthTriangle.spin6,MellinOddKKFourthTriangle.spin4,MellinOddKKFourthTriangle.spin2,MellinOddKKFifthTriangle.spin6,MellinOddKKFifthTriangle.spin4,den,num,coeff,horner]
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem low_certificate (p:ℚ):55^13*num p=hom low p (55-p) :=by
  norm_num [low,num,coeff,horner,hom];ring

theorem middle_certificate (p:ℚ):-(2586^13)*num p=hom middle (p-57) (2643-p) :=by
  norm_num [middle,num,coeff,horner,hom];ring

theorem high_certificate (p:ℚ):num p=horner high (p-2645) :=by
  norm_num [high,num,coeff,horner];ring

theorem signs (b:ℕ):
    (b≤26→0<measured (oddCharge b)) ∧
    (27≤b→b≤1320→measured (oddCharge b)<0) ∧
    (1321≤b→0<measured (oddCharge b)) :=by
  let p:=oddCharge b
  have P:1<p:=MellinOddKKResolvedMixingInvariants.regular b
  have p0:0<p:=by linarith
  have D:=den_pos p0
  change (_→0<measured p) ∧ (_→_→measured p<0) ∧ (_→0<measured p)
  rw [rational P]
  refine ⟨fun h=>?_,fun h k=>?_,fun h=>?_⟩
  · have l:p≤55:=by unfold p oddCharge;exact_mod_cast (show 2*b+3≤55 by omega)
    have v:0≤55-p:=by linarith
    have A:0<hom low p (55-p):=by norm_num [low,hom];positivity
    rw [←low_certificate] at A;have z:0<num p:=by linarith
    positivity
  · have l:57≤p:=by unfold p oddCharge;exact_mod_cast (show 57≤2*b+3 by omega)
    have r:p≤2643:=by unfold p oddCharge;exact_mod_cast (show 2*b+3≤2643 by omega)
    have z:0≤p-57:=sub_nonneg.mpr l
    have w:0≤2643-p:=sub_nonneg.mpr r
    have A:0<hom middle (p-57) (2643-p):=by
      rcases lt_or_eq_of_le w with positive|zero
      · norm_num [middle,hom];positivity
      · have positive:0<p-57:=by linarith
        norm_num [middle,hom];positivity
    rw [←middle_certificate] at A
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) D
  · have l:2645≤p:=by unfold p oddCharge;exact_mod_cast (show 2645≤2*b+3 by omega)
    have z:0≤p-2645:=sub_nonneg.mpr l
    have A:0<num p:=by rw [high_certificate];norm_num [high,horner];positivity
    positivity

#print axioms signs
end AdS4CFT3.MellinOddKKFifthAngularSignBands
