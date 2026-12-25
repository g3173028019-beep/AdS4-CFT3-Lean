import AdS4CFT3.ThermalHairHomogeneousFreeQuotientHorizonChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Raw two-control temperature and BF ratio derivatives

Write the actual free quotient Hawking gravity and BF ratio as
K=2+a²Q(a²,c), χ=χ₀+log(1−a²c)/2+a²P(a²,c).
Their regular two-control derivatives are computed in ordinary
raw coordinates (a,c). The log shift is the literal physical
moving-radius conversion, not a frozen compact scheme.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientSquareControl (x:ℝ×ℝ):ℝ×ℝ:=(x.1^2,x.2)

def freeQuotientMeasuredGravity (Q:(ℝ×ℝ)→ℝ) (x:ℝ×ℝ):ℝ:=
  2+x.1^2*Q (freeQuotientSquareControl x)

def freeQuotientMeasuredRatio (P:(ℝ×ℝ)→ℝ) (χ₀:ℝ) (x:ℝ×ℝ):ℝ:=
  χ₀+Real.log (1-x.1^2*x.2)/2+x.1^2*P (freeQuotientSquareControl x)

theorem free_quotient_gravity_partials
    {Q:(ℝ×ℝ)→ℝ} {a c:ℝ} (D:DifferentiableAt ℝ Q (a^2,c)):
    HasDerivAt (fun s=>freeQuotientMeasuredGravity Q (s,c))
      (2*a*(Q (a^2,c)+a^2*fderiv ℝ Q (a^2,c) (1,0))) a∧
    HasDerivAt (fun s=>freeQuotientMeasuredGravity Q (a,s))
      (a^2*fderiv ℝ Q (a^2,c) (0,1)) c:=by
  let L:=fderiv ℝ Q (a^2,c)
  have JD:HasFDerivAt Q L (a^2,c):=D.hasFDerivAt
  have da:HasDerivAt (fun s:ℝ=>s^2) (2*a) a:=by simpa using (hasDerivAt_id' a).fun_pow 2
  have A:HasDerivAt (fun s:ℝ=>(s^2,c)) ((2*a),0) a:=da.prodMk (hasDerivAt_const a c)
  have C:HasDerivAt (fun s:ℝ=>(a^2,s)) ((0:ℝ),1) c:=(hasDerivAt_const c (a^2)).prodMk (hasDerivAt_id' c)
  have Qa:=JD.comp_hasDerivAt a A
  have Qc:=JD.comp_hasDerivAt c C
  constructor
  · have H:= (da.fun_mul Qa).const_add 2
    apply H.congr_deriv
    have e:((2*a,0):ℝ×ℝ)=(2*a) • ((1:ℝ),(0:ℝ)):=by apply Prod.ext <;> simp
    simp only [Function.comp_apply,e,map_smul,smul_eq_mul]
    change _=2*a*(Q (a^2,c)+a^2*L (1,0))
    ring
  · have H:= (Qc.const_mul (a^2)).const_add 2
    exact H

theorem free_quotient_ratio_partials
    {P:(ℝ×ℝ)→ℝ} {χ₀ a c:ℝ} (D:DifferentiableAt ℝ P (a^2,c))
    (pos:0<1-a^2*c):
    HasDerivAt (fun s=>freeQuotientMeasuredRatio P χ₀ (s,c))
      (2*a*(P (a^2,c)+a^2*fderiv ℝ P (a^2,c) (1,0)-c/(2*(1-a^2*c)))) a∧
    HasDerivAt (fun s=>freeQuotientMeasuredRatio P χ₀ (a,s))
      (a^2*(fderiv ℝ P (a^2,c) (0,1)-1/(2*(1-a^2*c)))) c:=by
  let L:=fderiv ℝ P (a^2,c)
  have JD:HasFDerivAt P L (a^2,c):=D.hasFDerivAt
  have da:HasDerivAt (fun s:ℝ=>s^2) (2*a) a:=by simpa using (hasDerivAt_id' a).fun_pow 2
  have A:HasDerivAt (fun s:ℝ=>(s^2,c)) ((2*a),0) a:=da.prodMk (hasDerivAt_const a c)
  have C:HasDerivAt (fun s:ℝ=>(a^2,s)) ((0:ℝ),1) c:=(hasDerivAt_const c (a^2)).prodMk (hasDerivAt_id' c)
  have Pa:=JD.comp_hasDerivAt a A
  have Pc:=JD.comp_hasDerivAt c C
  have la:HasDerivAt (fun s:ℝ=>1-s^2*c) (-2*a*c) a:=by
    apply ((da.mul_const c).const_sub 1).congr_deriv
    ring
  have lc:HasDerivAt (fun s:ℝ=>1-a^2*s) (-a^2) c:=by
    simpa using (((hasDerivAt_id' c).const_mul (a^2)).const_sub 1)
  constructor
  · have H:=(((la.log pos.ne').div_const 2).const_add χ₀).fun_add (da.fun_mul Pa)
    apply H.congr_deriv
    have e:((2*a,0):ℝ×ℝ)=(2*a) • ((1:ℝ),(0:ℝ)):=by apply Prod.ext <;> simp
    simp only [Function.comp_apply,e,map_smul,smul_eq_mul]
    field_simp [pos.ne'] <;> ring
  · have H:=(((lc.log pos.ne').div_const 2).const_add χ₀).fun_add (Pc.const_mul (a^2))
    apply H.congr_deriv
    field_simp [pos.ne'] <;> ring

#print axioms free_quotient_gravity_partials
#print axioms free_quotient_ratio_partials
end AdS4CFT3.Scalar.Thermal.Homogeneous
