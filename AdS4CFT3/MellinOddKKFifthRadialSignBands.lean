import AdS4CFT3.MellinOddKKFifthCompleteMatch
import AdS4CFT3.MellinOddKKChargeSignBands
/-!
# Signed three-mode mixing after shifting the radial window by one

The actual normalized 3×3 determinant is positive through odd p=29,
negative on 31≤p≤643, and positive from 645. The shifted window
samples a fifth-diagonal primary missed by the earlier 3×3 diagnostic.
All three sign intervals are polynomial certificates, not a shell scan;
positive diagonal products are removed independently from each row.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialSignBands
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKThreeChannelDeterminant (det diag discriminant horner)
open MellinOddKKChargeSignBands (hom)
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

def view (p:ℚ) (i j:ℕ):ℚ:=table p (i+1) (j+0)
def measured (p:ℚ):ℚ:=discriminant (fun i j=>spectrum p (i+1) (j+0))

theorem physical {p:ℚ} (hp:1<p):measured p=discriminant (view p) :=by
  have value (i j:ℕ) (u:i≤2) (v:j≤2):spectrum p (i+1) (j+0)=view p i j:=
    MellinOddKKFifthCompleteMatch.complete hp (by omega)
  simp only [measured,discriminant,det,diag,value 0 0 (by decide) (by decide),value 0 1 (by decide) (by decide),value 0 2 (by decide) (by decide),value 1 0 (by decide) (by decide),value 1 1 (by decide) (by decide),value 1 2 (by decide) (by decide),value 2 0 (by decide) (by decide),value 2 1 (by decide) (by decide),value 2 2 (by decide) (by decide)]

def coeff:List ℤ:=[128878309481782131887616,373051357114520754996480,501558461477743327119648,416132823121128058038336,238698458466647746635552,100478685840285932181032,32142810197884563701678,7980113817014090439794,1555763536325629925540,239214613852017205911,28930995500768690919,2721225774606145231,194212966382439572,9980151627321129,321457550552987,2718783974820,-292150890468,-15236570832,-327634672,-2624576,4928]
def num (p:ℚ):ℚ:=horner coeff p
def den (p:ℚ):ℚ:=385*(p+3)*(p+5)*(p+6)*(p+9)*(p+10)*(p+12)*(2*p+9)*(2*p+11)^2*(2*p+13)*(2*p+15)^2*(2*p+17)^2*(2*p+19)*(3*p+10)*(7*p^3+118*p^2+624*p+992)*(143*p^4+4914*p^3+60148*p^2+300936*p+478944)
def low:List ℤ:=[128878309481782131887616,13769106903071265287646720,688528767686784429814323840,21421508035016622569857194240,464884335676826062335512046720,7476924889372221900513047096064,92414700980105189755561376031360,898141550090767815309639347070720,6963202158541524585826188066875520,43431189806693653651337908275912960,218734713268662641558110655166746496,888992626295329922055257343611170560,2901454953128662587721350058139713920,7530515238211299167712169634070232320,15296563315923479561291520098171813760,23725328746724836362928427314049835264,27041980863618181174465678295612545920,21274738943882300526389741064761207040,10302512259196803741382496096820311040,2350737557131145479356926823646187520,48066041746370535033698575141257216]
def middle:List ℤ:=[34158526353035427046551653585327625,78548647797592264956219380116738399800,22252907435862880072680540679316531987370,3119126017189576775356578995951931494758368,277617992562779471230161641726216001407141097,17453656797074905846206844490698933752185739936,821009034082923161305983022258969165307841308184,29913040118400774966412531367209781433551882133696,862655454963910109197911357328211916608030731500978,19955760116898343152055913238402634080333982284788688,372995063549564383282724897658615877008900796799469660,5645671022513227473227402039654834834462901752248655616,69029700487546311385934217624833555808230632478140814010,676705961498283847537996686879790217104276923601095468960,5246347186624638504023130568143336776762384583413686910808,31458120229131260573142995231673961265486390079748510716480,140769008666504565872639923565078004286209319496419341521829,442668868421620027181722730147649082988973710547727521748920,872982717189207307358426603803365202886853272819848563213450,812748704263073034319428586212372785773436283508810040724000,759290827451338427166778314358181949728937760348067728125]
def high:List ℤ:=[2005540877863127156593897927120401584490001709580031412541,1463844460165725067947523969043280350801686627577249643975,41843808325946414455108572433351238904002443540125906483,574602740103911501594065244036445321228922742271817371,4985831130756828716408387162278391378421487149676752,30581562975630180051123629381154207367367802871367,140783356616372105940826173929363905986742614713,504281042194795050100923925576397072092615844,1438034915873733580697705849750696441669645,3312696866575887758700831408103542929211,6218704825681807950149537531156505789,9552142086240017074264080293895061,12005345207036865275348044961162,12294873705915000927534856239,10170243534894947381092487,6696002776759765708260,3428951249608308252,1316958749848848,357040714448,60946624,4928]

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

theorem low_certificate (p:ℚ):30^20*num p=hom low p (30-p) :=by
  norm_num [low,num,coeff,horner,hom];ring

theorem middle_certificate (p:ℚ):-(612^20)*num p=hom middle (p-31) (643-p) :=by
  norm_num [middle,num,coeff,horner,hom];ring

theorem high_certificate (p:ℚ):num p=horner high (p-645) :=by
  norm_num [high,num,coeff,horner];ring

theorem signs (b:ℕ):
    (b≤13→0<measured (oddCharge b)) ∧
    (14≤b→b≤320→measured (oddCharge b)<0) ∧
    (321≤b→0<measured (oddCharge b)) :=by
  let p:=oddCharge b
  have P:1<p:=MellinOddKKResolvedMixingInvariants.regular b
  have p0:0<p:=by linarith
  have D:=den_pos p0
  change (_→0<measured p) ∧ (_→_→measured p<0) ∧ (_→0<measured p)
  rw [rational P]
  refine ⟨fun h=>?_,fun h k=>?_,fun h=>?_⟩
  · have l:p≤29:=by unfold p oddCharge;exact_mod_cast (show 2*b+3≤29 by omega)
    have v:0≤30-p:=by linarith
    have A:0<hom low p (30-p):=by norm_num [low,hom];positivity
    rw [←low_certificate] at A;have z:0<num p:=by linarith
    positivity
  · have l:31≤p:=by unfold p oddCharge;exact_mod_cast (show 31≤2*b+3 by omega)
    have r:p≤643:=by unfold p oddCharge;exact_mod_cast (show 2*b+3≤643 by omega)
    have z:0≤p-31:=sub_nonneg.mpr l
    have w:0≤643-p:=sub_nonneg.mpr r
    have A:0<hom middle (p-31) (643-p):=by
      rcases lt_or_eq_of_le w with positive|zero
      · norm_num [middle,hom];positivity
      · have positive:0<p-31:=by linarith
        norm_num [middle,hom];positivity
    rw [←middle_certificate] at A
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) D
  · have l:645≤p:=by unfold p oddCharge;exact_mod_cast (show 645≤2*b+3 by omega)
    have z:0≤p-645:=sub_nonneg.mpr l
    have A:0<num p:=by rw [high_certificate];norm_num [high,horner];positivity
    positivity

#print axioms signs
end AdS4CFT3.MellinOddKKFifthRadialSignBands
