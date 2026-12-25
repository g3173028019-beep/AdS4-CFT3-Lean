import AdS4CFT3.HorizonRankLoss
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Constructing the nonsingular Kruskal chart of the charged planar brane
Normalize UV=ρ by ρ′(1)=−1. A regular primitive explicitly removes the
tortoise logarithm; existence and differentiability of the radial inverse are
proved with the one-dimensional inverse-function theorem. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.Kruskal
def fac(a r:ℝ):=r^3+r^2+r-a
def reg(a r:ℝ):= -(r^2+(a-1)*r+a)/max ((3-a)/2) (fac a r)
def primitive(a r:ℝ):=∫ z in (1:ℝ)..r,reg a z
def rho(a r:ℝ):=(1-r)*Real.exp (primitive a r)
def coef(a r:ℝ):= -fac a r/(2*(kap a)^2*r^2*Real.exp (primitive a r))
lemma fac1(a:ℝ):fac a 1=3-a:=by unfold fac;ring
lemma factor(a:ℝ){r:ℝ}(z:r≠0):BG.U a r=(r-1)*fac a r/r^2:=by
  unfold BG.U fac;field_simp [z] <;> ring
lemma reg_cont{a:ℝ}(h:a<3):Continuous (reg a):=by
  unfold reg fac;fun_prop (disch:=intro r;exact (lt_of_lt_of_le (by linarith :0<(3-a)/2) (le_max_left _ _)).ne')
lemma dJ {a:ℝ}(h:a<3)(r:ℝ):HasStrictDerivAt (primitive a) (reg a r) r:=
  (reg_cont h).integral_hasStrictDerivAt 1 r
@[simp] lemma J1(a:ℝ):primitive a 1=0:=by simp[primitive]
@[simp] lemma rho1(a:ℝ):rho a 1=0:=by simp[rho]
lemma drho{a:ℝ}(h:a<3)(r:ℝ):HasStrictDerivAt (rho a)
    ((-1)*Real.exp (primitive a r)+(1-r)*(Real.exp (primitive a r)*reg a r)) r:=by
  change HasStrictDerivAt ((fun x:ℝ=>1-id x)*(fun x=>Real.exp (primitive a x))) _ r
  apply (((hasStrictDerivAt_id r).const_sub 1).mul ((dJ h r).exp)).congr_deriv
  simp <;> ring
lemma horizon_d {a:ℝ}(h:a<3):HasStrictDerivAt (rho a) (-1) 1:=by simpa using drho h 1
lemma reg_out {a r:ℝ}(h:a<3)(hr:1≤r):reg a r= -(r^2+(a-1)*r+a)/fac a r:=by
  have p:1≤r^2:=one_le_pow₀ hr
  have q:1≤r^3:=one_le_pow₀ hr
  unfold reg;rw [max_eq_right (by unfold fac; linarith)]
/-- ρ′/ρ=2κ/F, the product-coordinate form of the exact tortoise equation.
2κ²ρA=F gives the coefficient of 2dUdV in the transformed metric. -/
theorem exterior {a r:ℝ}(h:a<3)(hr:1<r):
  BG.U a r*deriv (rho a) r=2*kap a*rho a r ∧ 2*(kap a)^2*rho a r*coef a r=BG.U a r:=by
  have z:r≠0:=by linarith
  have k:kap a≠0:=by unfold kap;linarith
  have f:fac a r≠0:=by
    have p:1≤r^2:=one_le_pow₀ hr.le;have q:1≤r^3:=one_le_pow₀ hr.le
    unfold fac; linarith
  rw [(drho h r).hasDerivAt.deriv,reg_out h hr.le,factor a z]
  constructor
  · unfold rho;field_simp [z,f];unfold kap fac;ring
  · unfold rho coef;field_simp [z,k,(Real.exp_pos (primitive a r)).ne'] <;> ring
def radius {a:ℝ}(h:a<3):ℝ→ℝ:=(horizon_d h).localInverse (rho a) (-1) 1 (by norm_num)
lemma radius1 {a:ℝ}(h:a<3):radius h 0=1:=by
  have e:∀ᶠ r in 𝓝 (1:ℝ),radius h (rho a r)=r:=(horizon_d h).eventually_left_inverse (by norm_num)
  simpa using e.self_of_nhds
lemma radiusD {a:ℝ}(h:a<3):HasStrictDerivAt (radius h) (-1) 0:=by
  simpa [radius] using (horizon_d h).to_localInverse (by norm_num : (-1:ℝ)≠0)
theorem inverse_chart {a:ℝ}(h:a<3):
    (∀ᶠ r in 𝓝 (1:ℝ),radius h (rho a r)=r) ∧ (∀ᶠ z in 𝓝 (0:ℝ),rho a (radius h z)=z):=by
  refine ⟨(horizon_d h).eventually_left_inverse (by norm_num),?_⟩
  simpa only [radius,rho1] using (horizon_d h).eventually_right_inverse (by norm_num : (-1:ℝ)≠0)
def warp {a:ℝ}(h:a<3)(z:ℝ):=(radius h z)^2
def nullCoef {a:ℝ}(h:a<3)(z:ℝ):=coef a (radius h z)
theorem horizon_coeffs{a:ℝ}(h:a<3):
    nullCoef h 0= -(1/kap a) ∧ warp h 0=1 ∧ HasDerivAt (warp h) (-2) 0 ∧
    DifferentiableAt ℝ (nullCoef h) 0:=by
  have k:0<kap a:=by unfold kap;linarith
  have c:(fun r:ℝ=>Real.exp (primitive a r)) 1≠0:=(Real.exp_pos _).ne'
  have d:DifferentiableAt ℝ (primitive a) 1:=(dJ h 1).hasDerivAt.differentiableAt
  refine ⟨?_,?_,?_,?_⟩
  · unfold nullCoef coef;rw [radius1 h,fac1];simp only [one_pow,J1,Real.exp_zero,mul_one]
    field_simp [k.ne'];unfold kap;ring
  · simp[warp,radius1]
  · unfold warp;convert (radiusD h).hasDerivAt.fun_pow 2 using 1 <;> simp [radius1] <;> ring
  · apply DifferentiableAt.comp (g:=coef a) (f:=radius h)
    · rw [radius1];unfold coef fac;fun_prop (disch:=positivity)
    · exact (radiusD h).hasDerivAt.differentiableAt
/-- Independently evaluated from the Kruskal metric coefficients. -/
theorem screening_mass{a:ℝ}(h:a<3):deriv (warp h) 0 / nullCoef h 0=2*kap a:=by
  obtain ⟨hA,_,hB,_⟩:=horizon_coeffs h
  rw [hA,hB.deriv];simp [div_eq_mul_inv] <;> ring
end AdS4CFT3.Planar.Hor.Kruskal
