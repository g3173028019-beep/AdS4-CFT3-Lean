import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Standard first-gradient tensor profile of a planar charged AdS₄ brane

In ingoing fluid/gravity gauge the traceless metric correction is
2σᵢⱼ r² F(r). For r_h=1 its reduced tensor equation is
(r⁴ f F′)′ = −2r. The regular horizon condition fixes the integration
constant, while absence of a boundary metric source fixes the additive
constant. The verified formulas below use the charged blackening
factor f=1−(1+a)u³+a u⁴ at u=r_h/r and are valid on the whole
nonextremal exterior a<3. Compare Moitra, Sake & Trivedi,
https://arxiv.org/abs/2005.00016 , eqs. (4.1), (5.22), (5.25);
their displayed near-extremal solution is not used as a finite-T proof.
-/
noncomputable section
set_option maxHeartbeats 370000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Tensor

def black (a u:ℝ) := 1-(1+a)*u^3+a*u^4
def regularizer (a u:ℝ) := 1+u+u^2-a*u^3
def kernel (a u:ℝ) := (1+u)/regularizer a u
def clip (u:ℝ) := max 0 (min u 1)
def safeKernel (a u:ℝ) := kernel a (clip u)
def profile (a u:ℝ) := ∫s in (0:ℝ)..u,safeKernel a s

theorem factor (a u:ℝ) : black a u=(1-u)*regularizer a u := by unfold black regularizer;ring

theorem regularizer_positive {a u:ℝ} (hot:a<3) (hu:u∈Icc (0:ℝ) 1) : 0<regularizer a u := by
  have eq:regularizer a u=(1-u)*(1+2*u+3*u^2)+(3-a)*u^3 := by unfold regularizer;ring
  rw [eq];by_cases hz:u=1
  · rw [hz];norm_num;linarith
  · have p:=sub_pos.mpr (lt_of_le_of_ne hu.2 hz)
    exact add_pos_of_pos_of_nonneg (mul_pos p (by nlinarith only [hu.1,sq_nonneg u])) (mul_nonneg (sub_nonneg.mpr hot.le) (pow_nonneg hu.1 3))

theorem clipped (u:ℝ) : clip u∈Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩

theorem clip_inside {u:ℝ} (h:u∈Icc (0:ℝ) 1) : clip u=u := by unfold clip;rw [min_eq_left h.2,max_eq_right h.1]

theorem safe_continuous {a:ℝ} (hot:a<3) : Continuous (safeKernel a) := by
  have c:Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  unfold safeKernel kernel;apply (continuous_const.add c).div _ (fun x=>(regularizer_positive hot (clipped x)).ne')
  unfold regularizer;fun_prop

theorem profile_derivative {a u:ℝ} (hot:a<3) (hu:u∈Icc (0:ℝ) 1) :
    HasDerivAt (profile a) (kernel a u) u := by
  have c:=safe_continuous hot
  have e:HasDerivAt (profile a) (safeKernel a u) u := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  simpa only [safeKernel,clip_inside hu] using e

@[simp] theorem boundary (a:ℝ) : profile a 0=0 := by simp [profile]

theorem regular_flux {a u:ℝ} (hot:a<3) (hu:u∈Icc (0:ℝ) 1) :
    black a u*deriv (profile a) u=1-u^2 := by
  rw [(profile_derivative hot hu).deriv,factor,kernel]
  field_simp [(regularizer_positive hot hu).ne'];ring

theorem horizon_trace {a:ℝ} (hot:a<3) : deriv (profile a) 1=2/(3-a) := by
  rw [(profile_derivative hot (show (1:ℝ)∈Icc (0:ℝ) 1 by simp)).deriv];norm_num [kernel,regularizer]

def areal (a h r:ℝ) := profile a (h/r)/h
def flux (a h r:ℝ) := r^4*black a (h/r)*deriv (areal a h) r

theorem areal_derivative {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h≤r) :
    HasDerivAt (areal a h) (-kernel a (h/r)/r^2) r := by
  have rp:=hp.trans_le hr
  have mem:h/r∈Icc (0:ℝ) 1 := ⟨(div_pos hp rp).le,(div_le_one rp).mpr hr⟩
  apply (((profile_derivative hot mem).comp r ((hasDerivAt_const r h).fun_div (hasDerivAt_id' r) rp.ne')).div_const h).congr_deriv
  field_simp [hp.ne',rp.ne'];ring

theorem radial_flux {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h≤r) : flux a h r=h^2-r^2 := by
  have rp:= hp.trans_le hr;have mem:h/r∈Icc (0:ℝ) 1 := ⟨(div_pos hp rp).le,(div_le_one rp).mpr hr⟩
  have e:=regular_flux hot mem;rw [(profile_derivative hot mem).deriv] at e
  unfold flux;rw [(areal_derivative hot hp hr).deriv]
  field_simp [rp.ne'] at e ⊢;linear_combination (norm:=ring) -e

theorem tensor_equation {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) :
    HasDerivAt (flux a h) (-2*r) r := by
  have d:HasDerivAt (fun x:ℝ=>h^2-x^2) (-2*r) r := by
    apply (((hasDerivAt_id' r).fun_pow 2).const_sub (h^2)).congr_deriv;ring
  apply d.congr_of_eventuallyEq;filter_upwards [Ioi_mem_nhds hr] with x hx;exact radial_flux hot hp hx.le

end AdS4CFT3.Planar.Hydro.FluidGravity.Tensor
