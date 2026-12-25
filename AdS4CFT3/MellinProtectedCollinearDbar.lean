import AdS4CFT3.MellinContactDoubleFourier
import AdS4CFT3.MellinContactPhysicalBetaProfile
/-!
# The angular Mellin integral of the twist-two [0040] primary pole

At x=1 the angular Barnes pair is Γ(y)²Γ(1−y)² on Re y=1/2.
This file retains V^{-y} at every V>0. The shifted Fourier
convolution is elementary after the logit substitution. No assumption
on completeness of an arbitrary tower of CFT moments is used.
-/
namespace AdS4CFT3.MellinProtectedCollinearDbar
open Real Set MeasureTheory FourierTransform
open scoped FourierTransform
open MellinContactPhysicalBetaProfile (G hc h)
open MellinContactDoubleFourier (phase)
noncomputable section

def pair (ξ:ℝ):ℂ:=G (1/2) (-2*π*ξ)*G (1/2) (-(-2*π*ξ))
def profile:=hc (1/2) (1/2)
def angular (v:ℝ):ℂ:=(1/sqrt v:ℝ)*(∫ξ:ℝ,phase ξ (-log v)*pair ξ^2)
def euler (v:ℝ):ℝ:=∫u in (0:ℝ)..1,1/(v+(1-v)*u)
def collinear (v:ℝ):ℝ:=if v=1 then 1 else -log v/(1-v)

theorem fourier (ξ:ℝ):𝓕 profile ξ=pair ξ:=by
  rw [profile,MellinContactPhysicalBetaProfile.transform (by norm_num) (by norm_num)]
  unfold MellinContactPhysicalBetaProfile.qp pair
  norm_num

theorem contour_integrable (v:ℝ):
    Integrable (fun ξ:ℝ=>phase ξ (-log v)*pair ξ^2):=by
  have A:=MellinContactPhysicalBetaProfile.fti (a:=1/2) (c:=1/2) (by norm_num) (by norm_num)
  have H:=MellinContactPhysicalBetaProfile.hci (a:=1/2) (c:=1/2) (by norm_num) (by norm_num)
  have C:Continuous (𝓕 profile):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ H
  simp_rw [←fourier]
  apply (A.norm.mul_const (∫u,‖profile u‖)).mono'
  · unfold phase;fun_prop
  · filter_upwards with ξ
    rw [norm_mul,MellinContactDoubleFourier.phase_norm,one_mul,norm_pow,pow_two]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem correlation (v:ℝ):
    (∫ξ:ℝ,phase ξ (-log v)*pair ξ^2)=∫s:ℝ,profile s*profile (s-log v):=by
  have H:=MellinContactPhysicalBetaProfile.hci (a:=1/2) (c:=1/2) (by norm_num) (by norm_num)
  have F:=MellinContactPhysicalBetaProfile.fti (a:=1/2) (c:=1/2) (by norm_num) (by norm_num)
  have C:Continuous (𝓕 profile):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ H
  have T (x:ℝ):𝓕 (𝓕 profile) x=profile x:=
    MellinContactPhysicalBetaProfile.double (by norm_num) (by norm_num) x
  have E:=MellinContactDoubleFourier.translated profile (𝓕 profile)
    (MellinContactPhysicalBetaProfile.hcc _ _) C H F (-log v)
  simp_rw [T,fourier,←sq] at E
  simpa only [sub_eq_add_neg] using E.symm

theorem half_sq (x:ℝ):h (1/2) (1/2) x^2=sigmoid x*(1-sigmoid x):=by
  unfold h
  rw [mul_pow,←rpow_mul_natCast (sigmoid_pos _).le,
    ←rpow_mul_natCast (sub_pos.mpr (sigmoid_lt_one _)).le]
  norm_num

theorem half_nonneg (x:ℝ):0≤h (1/2) (1/2) x:=
  mul_nonneg (rpow_nonneg (sigmoid_pos _).le _) (rpow_nonneg (sub_pos.mpr (sigmoid_lt_one _)).le _)

theorem half_product {v:ℝ} (hv:0<v) (s:ℝ):
    h (1/2) (1/2) s*h (1/2) (1/2) (s-log v)/sqrt v =
      sigmoid s*(1-sigmoid s)/(v+(1-v)*sigmoid s):=by
  have Hp:0<exp (-s):=exp_pos _
  have Eq:exp (-(s-log v))=v*exp (-s):=by
    rw [show -(s-log v)=log v+(-s) by ring,exp_add,exp_log hv]
  have D:0<v+(1-v)*sigmoid s:=by
    have h1:=sigmoid_pos s;have h2:=sub_pos.mpr (sigmoid_lt_one s)
    nlinarith [mul_pos hv h2]
  apply (pow_left_inj₀ (div_nonneg (mul_nonneg (half_nonneg _) (half_nonneg _)) (sqrt_nonneg _))
    (div_nonneg (mul_nonneg (sigmoid_pos _).le (sub_pos.mpr (sigmoid_lt_one _)).le) D.le)
    (by decide:2≠0)).1
  rw [div_pow,mul_pow,half_sq,half_sq,Real.sq_sqrt hv.le,div_pow]
  have den:v+(1-v)*sigmoid s=(1+v*exp (-s))/(1+exp (-s)):=by
    rw [sigmoid_def];field_simp <;> ring
  rw [den]
  simp only [sigmoid_def,Eq]
  field_simp [hv.ne',(by positivity:1+exp (-s)≠0),(by positivity:1+v*exp (-s)≠0)] <;> ring

theorem to_euler {v:ℝ} (hv:0<v):angular v=(euler v:ℂ):=by
  let f (u:ℝ):=1/(v+(1-v)*u)
  have E:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn univ) f
  rw [image_univ,range_sigmoid,setIntegral_univ,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one] at E
  rw [angular,correlation,←integral_const_mul,euler,E,←integral_complex_ofReal]
  apply integral_congr_ae (.of_forall ?_);intro s
  unfold profile hc f
  rw [smul_eq_mul]
  push_cast
  exact_mod_cast (by linear_combination half_product hv s :
    1/sqrt v*(h (1/2) (1/2) s*h (1/2) (1/2) (s-log v))=
      sigmoid s*(1-sigmoid s)*(1/(v+(1-v)*sigmoid s)))

theorem euler_value {v:ℝ} (hv:0<v):euler v=collinear v:=by
  by_cases he:v=1
  · simp [he,euler,collinear]
  have nz:1-v≠0:=sub_ne_zero.mpr (Ne.symm he)
  have pos {u:ℝ} (hu:u∈Icc (0:ℝ) 1):0<v+(1-v)*u:=by
    by_cases hu':u=1
    · rw [hu'];linarith
    · nlinarith [mul_pos hv (show 0<1-u by have :=hu.2;rcases lt_or_eq_of_le this with H|H <;> first | linarith | contradiction),hu.1]
  let g:=fun u:ℝ=>log (v+(1-v)*u)/(1-v)
  have d (u:ℝ) (hu:u∈Icc (0:ℝ) 1):HasDerivAt g (1/(v+(1-v)*u)) u:=by
    have E:=((((hasDerivAt_id u).const_mul (1-v)).const_add v).log (pos hu).ne').div_const (1-v)
    simp only [id_eq,mul_one] at E
    convert E using 1 <;> first | rfl | field_simp [nz,(pos hu).ne'] <;> ring
  have C:ContinuousOn (fun u:ℝ=>1/(v+(1-v)*u)) (Icc 0 1):=
    continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn (fun u hu=>(pos hu).ne')
  rw [euler,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs=>d s (by simpa [uIcc_of_le zero_le_one] using hs))
    (C.intervalIntegrable_of_Icc zero_le_one),collinear,if_neg he]
  simp [g];ring
theorem full_angular {v:ℝ} (hv:0<v):angular v=(collinear v:ℂ):=by rw [to_euler hv,euler_value hv]
#print axioms correlation
#print axioms full_angular
end
end AdS4CFT3.MellinProtectedCollinearDbar
