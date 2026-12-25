import AdS4CFT3.ThermalHairHomogeneousActualSourceIndependentCurves
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Exact free-radius quotient chart in physical horizon controls

The original historical free-radius branch uses amplitude a and
shape control c with 1−R⁻²=a² c. Here a is the raw BF logarithmic amplitude, not the scalar tip.
On the positive-radius region the explicit map to (a,R) is
(a,(1−a² c)^(-1/2)). Away from the bald amplitude a=0, its
two tangent directions are independent; the shape derivative
is a² R³/2. Thus these parameters give genuine two-control
amplitude-radius coordinates whenever the actual branch exists. Physical scalar tip requires its actual additional normalization.

The same parametrization is singular at a=0, so it must not
be used to postulate independent bald tangent directions. This
module is the exact coordinate algebra/calculus of the
historical branch, not an assertion of its profile existence.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientHorizonRadius (a c:ℝ):ℝ:=(Real.sqrt (1-a^2*c))⁻¹

def freeQuotientAmplitudeRadiusChart (x:ℝ×ℝ):ℝ×ℝ:=(x.1,freeQuotientHorizonRadius x.1 x.2)

def freeQuotientInverseAmplitudeChart (x:ℝ×ℝ):ℝ×ℝ:=(x.1,(1-x.2⁻¹^2)/x.1^2)

theorem free_quotient_radius_pos {a c:ℝ} (p:0<1-a^2*c):
    0<freeQuotientHorizonRadius a c:=inv_pos.mpr (Real.sqrt_pos.mpr p)

theorem free_quotient_radius_shape {a c:ℝ} (p:0<1-a^2*c):
    1-(freeQuotientHorizonRadius a c)⁻¹^2=a^2*c:=by
  unfold freeQuotientHorizonRadius
  rw [inv_inv,Real.sq_sqrt p.le]
  ring

theorem free_quotient_radius_unique {a c R:ℝ} (rp:0<R)
    (shape:1-R⁻¹^2=a^2*c):
    R=freeQuotientHorizonRadius a c:=by
  have E:1-a^2*c=R⁻¹^2:=by linarith
  rw [freeQuotientHorizonRadius,E,Real.sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr rp.le),inv_inv]

theorem free_quotient_chart_inverse_left {a c:ℝ} (an:a≠0) (p:0<1-a^2*c):
    freeQuotientInverseAmplitudeChart (freeQuotientAmplitudeRadiusChart (a,c))=(a,c):=by
  apply Prod.ext
  · rfl
  · change (1-(freeQuotientHorizonRadius a c)⁻¹^2)/a^2=c
    rw [free_quotient_radius_shape p]
    field_simp [an]

theorem free_quotient_chart_inverse_right {a R:ℝ} (an:a≠0) (rp:0<R):
    freeQuotientAmplitudeRadiusChart (freeQuotientInverseAmplitudeChart (a,R))=(a,R):=by
  apply Prod.ext
  · rfl
  · change freeQuotientHorizonRadius a ((1-R⁻¹^2)/a^2)=R
    symm
    apply free_quotient_radius_unique rp
    field_simp [an]

theorem free_quotient_radius_derivative
    {t δa δc:ℝ} {a c:ℝ→ℝ} (DA:HasDerivAt a δa t) (DC:HasDerivAt c δc t)
    (pos:0<1-(a t)^2*c t):
    HasDerivAt (fun s=>freeQuotientHorizonRadius (a s) (c s))
      ((freeQuotientHorizonRadius (a t) (c t))^3*(2*a t*δa*c t+(a t)^2*δc)/2) t:=by
  have H:= (hasDerivAt_const t (1:ℝ)).fun_sub ((DA.pow 2).mul DC)
  have D:HasDerivAt (fun s=>1-(a s)^2*c s) (-(2*a t*δa*c t+(a t)^2*δc)) t:=by
    apply H.congr_deriv
    simp <;> ring
  have K:= (D.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne'
  apply K.congr_deriv
  unfold freeQuotientHorizonRadius
  field_simp [(Real.sqrt_pos.mpr pos).ne'] <;> ring

theorem free_quotient_amplitude_radius_chart_fderiv {a c:ℝ} (p:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    HasFDerivAt freeQuotientAmplitudeRadiusChart (realThermalJacobian 1 0 (R^3*a*c) (R^3*a^2/2)) (a,c):=by
  let R:=freeQuotientHorizonRadius a c
  have diff:DifferentiableAt ℝ freeQuotientAmplitudeRadiusChart (a,c):=by
    have e:DifferentiableAt ℝ (fun x:ℝ×ℝ=>1-x.1^2*x.2) (a,c):=by fun_prop
    have sd:DifferentiableAt ℝ (fun x:ℝ×ℝ=>Real.sqrt (1-x.1^2*x.2)) (a,c):=(e.hasFDerivAt.sqrt p.ne').differentiableAt
    have iv:=sd.inv (Real.sqrt_pos.mpr p).ne'
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt).prodMk iv
  have A:HasDerivAt (fun s:ℝ=>freeQuotientAmplitudeRadiusChart (s,c)) (1,R^3*a*c) a:=by
    have Q:=free_quotient_radius_derivative (hasDerivAt_id' a) (hasDerivAt_const a c) p
    have Q0:HasDerivAt (fun s=>freeQuotientHorizonRadius s c) (R^3*a*c) a:=by
      apply Q.congr_deriv
      simp [R] <;> ring
    exact (hasDerivAt_id' a).prodMk Q0
  have C:HasDerivAt (fun s:ℝ=>freeQuotientAmplitudeRadiusChart (a,s)) (0,R^3*a^2/2) c:=by
    have Q:=free_quotient_radius_derivative (hasDerivAt_const c a) (hasDerivAt_id' c) p
    have Q0:HasDerivAt (fun s=>freeQuotientHorizonRadius a s) (R^3*a^2/2) c:=by
      apply Q.congr_deriv
      simp [R] <;> ring
    exact (hasDerivAt_const c a).prodMk Q0
  have aJet:HasDerivAt (fun s:ℝ=>(s,c)) ((1:ℝ),0) a:=(hasDerivAt_id' a).prodMk (hasDerivAt_const a c)
  have cJet:HasDerivAt (fun s:ℝ=>(a,s)) ((0:ℝ),1) c:=(hasDerivAt_const c a).prodMk (hasDerivAt_id' c)
  let L:=realThermalJacobian 1 0 (R^3*a*c) (R^3*a^2/2)
  have A1:HasDerivAt (fun s:ℝ=>freeQuotientAmplitudeRadiusChart (s,c)) (L (1,0)) a:=by
    simpa [L,realThermalJacobian,smul_eq_mul] using A
  have C1:HasDerivAt (fun s:ℝ=>freeQuotientAmplitudeRadiusChart (a,s)) (L (0,1)) c:=by
    simpa [L,realThermalJacobian,smul_eq_mul] using C
  exact genuine_chart_derivative_from_independent_curves (L:=L) (u:=(1,0)) (v:=(0,1))
    (t₁:=a) (t₂:=c) (h₁:=fun s=>(s,c)) (h₂:=fun s=>(a,s)) diff (by norm_num) rfl rfl aJet cJet A1 C1
    (Eventually.of_forall fun _=>rfl) (Eventually.of_forall fun _=>rfl)

theorem free_quotient_amplitude_radius_independent_tangents {a c:ℝ} (an:a≠0) (p:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    let v:ℝ×ℝ:=(1,R^3*a*c)
    let w:ℝ×ℝ:=(0,R^3*a^2/2)
    v.1*w.2-v.2*w.1>0:=by
  dsimp only
  simp only [one_mul,mul_zero,sub_zero]
  exact div_pos (mul_pos (pow_pos (free_quotient_radius_pos p) _) (sq_pos_of_ne_zero an)) (by norm_num)

#print axioms free_quotient_amplitude_radius_chart_fderiv
#print axioms free_quotient_amplitude_radius_independent_tangents
end AdS4CFT3.Scalar.Thermal.Homogeneous
