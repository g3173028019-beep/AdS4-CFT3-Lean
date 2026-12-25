import AdS4CFT3.M2QuarticFischer
import AdS4CFT3.M2QuarticTransform
import AdS4CFT3.M2FlavorRotation
import AdS4CFT3.M2RankTwoStress
/-! # The non-Ward-determined N = 3 protected extremal OPE coefficient -/
namespace AdS4CFT3.M2RankThreeExtremal
noncomputable section
open Real MeasureTheory M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic
open M2RankThreeMeasure M2QuarticTransform M2RankThreeIntegral M2FlavorRotation MvPolynomial
open scoped BigOperators
def qnorm4 (u v:ℝ):ℝ:=M2QuarticFischer.pattern ((M2RankThreeMeasure.S u)^2) ((M2RankThreeMeasure.S (u+v))^2) ((M2RankThreeMeasure.S v)^2)
lemma qchart4 (u v s:ℝ):M2QuarticFischer.radial (coord (xyz u v s))=qnorm4 u v:=by
  have a(i j:Fin 3):arg (coord (xyz u v s)) i j=((xyz u v s) i-(xyz u v s) j)/2:=by
    unfold arg coord;field_simp [ne_of_gt Real.pi_pos] <;>ring
  simp only [M2QuarticFischer.radial,M2QuarticFischer.b,sechG,a]
  have e₁:(xyz u v s 0-xyz u v s 1)/2= -u:=by dsimp [xyz];ring
  have e₂:(xyz u v s 0-xyz u v s 2)/2= -(u+v):=by dsimp [xyz];ring
  have e₃:(xyz u v s 1-xyz u v s 2)/2= -v:=by dsimp [xyz];ring
  rw [e₁,e₂,e₃];simp only [Real.cosh_neg,qnorm4,M2RankThreeMeasure.S]
inductive Leg | G | J | K
def leg:Leg→ℝ→ℝ
| .G=>g
| .J=>j
| .K=>k4
@[fun_prop] lemma cint (c:Leg):Continuous (leg c):=by
  cases c;exact cont_g;exact cont_j;exact cont_g.mul (cont_S.pow 4)
lemma lint (c:Leg):Integrable (leg c):=by cases c;exact g_int;exact j_int;exact k4_int
lemma bound (c:Leg) (u:ℝ):‖leg c u‖≤1:=by
  have hg:=g_le u;have hn:0≤g u:=(gb _).1
  cases c with
  | G=>simpa only [leg,Real.norm_of_nonneg hn] using hg
  | J=>change ‖j u‖≤1;rw [Real.norm_of_nonneg (j_bound u).1];exact (j_bound u).2.trans hg
  | K=>change ‖g u*(M2RankThreeMeasure.S u)^4‖≤1;rw [Real.norm_of_nonneg (mul_nonneg hn (pow_nonneg (Sb _).1.le _))];exact mul_le_one₀ hg (pow_nonneg (Sb _).1.le _) (pow_le_one₀ (Sb _).1.le (Sb _).2)
lemma even (c:Leg) (u:ℝ):leg c (-u)=leg c u:=by cases c <;>simp [leg,k4,j,g_even,AS]
abbrev Term:=Leg×Leg×Leg
def fn (a:Term) (p:ℝ×ℝ):ℝ:=leg a.1 p.1*leg a.2.1 p.2*leg a.2.2 (p.1+p.2)
def value (a:Term):ℝ:=Tri (leg a.1) (leg a.2.1) (leg a.2.2)
lemma swap (a b c:Leg):value (a,b,c)=value (b,a,c):=by
  let F:=fn (b,a,c)
  have hp:MeasurePreserving (Prod.swap:ℝ×ℝ→ℝ×ℝ) ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume):=Measure.measurePreserving_swap
  have hc:Continuous F:=by unfold F fn;fun_prop (disch:=exact cint _)
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F p.swap:=by unfold value Tri;apply integral_congr_ae;exact .of_forall fun p=>by dsimp [F,fn];rw [add_comm p.2];ring
       _=_:=hh.symm
lemma rotate (a b c:Leg):value (b,c,a)=value (a,b,c):=by
  let F:=fn (a,b,c)
  have hp:=measurePreserving_add_prod_neg_right (volume:Measure ℝ) volume
  have hc:Continuous F:=by unfold F fn;fun_prop (disch:=exact cint _)
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F (p.1+p.2,-p.1):=by unfold value Tri;apply integral_congr_ae;exact .of_forall fun p=>by dsimp [F,fn];rw [even,show p.1+p.2+-p.1=p.2 by ring];ring
       _=_:=hh.symm
def fs : List Term→(ℝ×ℝ)→ℝ
| [],_=>0
| x::xs,p=>fn x p+fs xs p
lemma fsInt (l:List Term):Integrable (fs l):=by
  induction l with
  | nil=>exact integrable_zero _ _ _
  | cons x xs ih=>exact (tri_int (lint x.1) (lint x.2.1) (cint x.2.2) (bound x.2.2)).add ih
lemma fsVal (l:List Term):(∫p:ℝ×ℝ,fs l p)=(l.map value).sum:=by
  induction l with
  | nil=>simp [fs]
  | cons x xs ih=>
    have hf:Integrable (fn x):=tri_int (lint x.1) (lint x.2.1) (cint x.2.2) (bound x.2.2)
    change (∫p:ℝ×ℝ,fn x p+fs xs p)=value x+(xs.map value).sum
    rw [integral_add hf (fsInt xs),ih];rfl
open Leg
def qTerms:List Term:=[(G,G,G),(J,G,G),(G,J,G),(G,G,J),(K,G,G),(G,K,G),(G,G,K),(J,J,G),(J,G,J),(G,J,J)]
lemma reduced4:(∫p:ℝ×ℝ,g p.1*g p.2*g (p.1+p.2)*qnorm4 p.1 p.2)=
    64*(Tri g g g+3*(Tri j g g+Tri k4 g g+Tri j j g)):=by
  have h(p:ℝ×ℝ):g p.1*g p.2*g (p.1+p.2)*qnorm4 p.1 p.2=64*fs qTerms p:=by
    simp [qTerms,fs,fn,leg,qnorm4,M2QuarticFischer.pattern,j,k4];ring
  simp_rw [h];rw [integral_const_mul,fsVal]
  simp only [qTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [swap G J G,rotate J G G,swap G K G,rotate K G G,rotate J J G,←rotate G J J]
  change 64*_=64*_;unfold value;simp only [leg];ring
theorem extremal_gram:paired ((rel 3 2)^2) ((rel 3 2)^2)=8*(840*π-2629)/(5*(π-3)):=by
  let B:=pairedBC ((rel 3 2)^2) ((rel 3 2)^2)
  have he(x:Config 3):B (coord x)=M2QuarticFischer.radial (coord x):=M2QuarticFischer.fixed_three _
  have hi:=gap_integrable B;simp_rw [he] at hi
  change (∫x:Config 3,QuantumGas.minor 1 x*B (coord x))/den 3=_
  simp_rw [he]
  rw [general_average (fun x=>M2QuarticFischer.radial (coord x)) qnorm4 (by unfold M2QuarticFischer.radial M2QuarticFischer.pattern M2QuarticFischer.b sechG arg coord;fun_prop (disch:=intro x;positivity)) hi qchart4,
    reduced4,gas_mass,M2RankThreeIntegral.integral_ggg,M2RankThreeIntegral.integral_jgg,integral_kgg,integral_jjg]
  have hp:pref≠0:=by unfold pref;positivity
  have hh:π-3≠0:=by linarith [pi_gt_three]
  field_simp [hp,pi_ne_zero,hh];ring
lemma traceless4 {R:Type*} [CommRing R] (A:M2CubicPrimitive.Mat 3 R) (h:A.trace=0):
    (2:R)*(A^4).trace=(A^2).trace^2:=by
  have ht:A 2 2= -(A 0 0+A 1 1):=by rw [Matrix.trace_fin_three] at h;linear_combination h
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,pow_succ,Matrix.mul_apply,Matrix.one_apply,ht];ring
theorem rank_three_exclusion:rel 3 4=(1/2:ℝ) • ((rel 3 2)^2):=by
  have he:(2:ℝ) • rel 3 4=(rel 3 2)^2:=by
    rw [two_smul,←two_mul];exact traceless4 _ (strip_tr (generic 3) (by decide))
  rw [←he,smul_smul];norm_num
lemma trans_rel (n d:ℕ):rename Prod.swap (rel n d)=rel n d:=by
  rw [rel,map_trPower]
  have h:(generic n).map (rename Prod.swap)=(generic n).transpose:=by apply Matrix.ext;intro i j;simp [generic]
  rw [h,transpose_power]
lemma opposite [NeZero N] (z:Config N) (d:ℕ):Wstar z (rel N d)=trR z e1 d:=by
  rw [dlift_eq,←down_power];change dlift z (rel N d)=dlift z (rename Prod.swap (rel N d));rw [trans_rel]
lemma fused [NeZero N] (z:Config N):
    vacuum (trR z e0 2*trR z e0 2*(trR z e1 2)^2)=ev z (pairedBC ((rel N 2)^2) ((rel N 2)^2)):=by
  rw [←operator_norm,W_lift,dlift_eq,map_pow,map_pow,←dlift_eq,opposite,←W_lift,actual_rel]
  change vacuum ((trR z e0 2)*(trR z e0 2)*(trR z e1 2)^2)=vacuum ((trR z e0 2)^2*(trR z e1 2)^2)
  simp only [pow_two]
def fusedObs (n:ℕ):ℝ:=(∫x:Config n,QuantumGas.minor 1 x*vacuum
    (trR (coord x) e0 2*trR (coord x) e0 2*(trR (coord x) e1 2)^2))/den n
theorem fused_integral (n:ℕ) [NeZero n]:fusedObs n=paired ((rel n 2)^2) ((rel n 2)^2):=by
  unfold fusedObs;simp_rw [fused];rfl
theorem physical_normalized:fusedObs 3^2/(paired (rel 3 2) (rel 3 2)^2*
    paired ((rel 3 2)^2) ((rel 3 2)^2))=2*(840*π-2629)*(π-3)/(5*(10*π-31)^2):=by
  rw [fused_integral]
  have hp:paired ((rel 3 2)^2) ((rel 3 2)^2)≠0:=by
    rw [extremal_gram];apply div_ne_zero;apply mul_ne_zero (by norm_num);linarith [pi_gt_d4]
    apply mul_ne_zero (by norm_num);linarith [pi_gt_three]
  have hn:paired (rel 3 2) (rel 3 2)≠0:=by erw [M2RankThreeStress.relative_quadratic];apply div_ne_zero;apply mul_ne_zero (by norm_num);linarith [pi_gt_d2];linarith [pi_gt_three]
  have hcancel (u v:ℝ) (h:u≠0) (h':v≠0):u^2/(v^2*u)=u/v^2:=by field_simp
  rw [hcancel _ _ hp hn,extremal_gram,M2RankThreeStress.relative_quadratic]
  have hh:π-3≠0:=by linarith [pi_gt_three]
  have hj:10*π-31≠0:=by linarith [pi_gt_d2]
  field_simp [hh,hj];ring
/-- CLPY's aligned highest-spin kinematic block contributes (3/8) λ².
The aligned correlator here is evaluated microscopically, with no OPE data input. -/
theorem physical_Bplus (s b c:ℝ):
    M2RankTwoStress.block s b c M2RankTwoStress.aligned=
      fusedObs 3/(paired (rel 3 2) (rel 3 2))^2 ↔
    b=(16:ℝ)/15*(π-3)*(840*π-2629)/(10*π-31)^2:=by
  rw [M2RankTwoStress.highest_projection,fused_integral,extremal_gram,M2RankThreeStress.relative_quadratic]
  have hh:π-3≠0:=by linarith [pi_gt_three]
  have hj:10*π-31≠0:=by linarith [pi_gt_d2]
  have hr:(8*(840*π-2629)/(5*(π-3)))/(2*(10*π-31)/(π-3))^2=
      (3/8:ℝ)*((16:ℝ)/15*(π-3)*(840*π-2629)/(10*π-31)^2):=by field_simp [hh,hj];ring
  rw [hr];constructor <;>intro h <;>linarith
#print axioms rank_three_exclusion
#print axioms physical_normalized
#print axioms physical_Bplus
end
end AdS4CFT3.M2RankThreeExtremal

