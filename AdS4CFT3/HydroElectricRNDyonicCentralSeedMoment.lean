import AdS4CFT3.PlanarPhase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Sign of the actual axial seed moment on the RN chaos slice Q²=3/5

The normalized positive horizon solution satisfies φ'/φ=h/g, with
f=(1−u)g. The identity (1−u)h+g=χ turns the apparently singular
Schwarzschild integrating factor into (1−u)φ(u)/φ(0). It yields a
strictly negative transverse photon momentum after EF-to-static
conversion. This argument requires neither numerical integration nor a
unitarity assertion at imaginary k.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment

def g (u:ℝ):ℝ:=1+u+u^2-(3/5:ℝ)*u^3
def h (u:ℝ):ℝ:=7/5+2/5*u-3/5*u^2
def f (u:ℝ):ℝ:=(1-u)*g u
def χ:ℝ:=12/5
theorem identity (u:ℝ):(1-u)*h u+g u=χ:=by unfold h g χ;ring

theorem positive {u:ℝ} (hu:u∈Icc (0:ℝ) 1):0<g u ∧ 0<h u:=by
  have cube:u^3≤u^2:=by nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2)]
  have sq:u^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (add_nonneg hu.1 zero_le_one)]
  unfold g h;constructor <;> nlinarith only [cube,sq,hu.1,sq_nonneg u]

/-- Only the local seed equation, its horizon normalization and true
tortoise derivative are needed. These interface directly with the
existing explicit exp-integral RN seed and tortoise. -/
structure Data where
  φ : ℝ→ℝ
  depth : ℝ→ℝ
  pos : ∀u∈Icc (0:ℝ) 1, 0<φ u
  seed : ∀u∈Icc (0:ℝ) 1, HasDerivAt φ ((h u/g u)*φ u) u
  depthD : ∀u∈Ico (0:ℝ) 1, HasDerivAt depth (f u)⁻¹ u
  normalized : φ 1=1
  zeroDepth : depth 0=0

theorem Data.continuous (a:Data):ContinuousOn a.φ (Icc (0:ℝ) 1):=
  fun u hu=>(a.seed u hu).continuousAt.continuousWithinAt

theorem Data.increasing (a:Data):StrictMonoOn a.φ (Icc (0:ℝ) 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) a.continuous
  intro u hu;rw [interior_Icc] at hu
  have ux: u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  rw [(a.seed u ux).deriv];exact mul_pos (div_pos (positive ux).2 (positive ux).1) (a.pos u ux)

theorem Data.weight (a:Data) {u:ℝ} (hu:u∈Ico (0:ℝ) 1):
    Real.exp (-χ*a.depth u)*a.φ u^2/a.φ 0^2=(1-u)*a.φ u/a.φ 0:=by
  let R:=fun x:ℝ=>Real.exp (-χ*a.depth x)*a.φ x/(1-x)
  have d:∀x∈uIcc (0:ℝ) u,HasDerivAt R 0 x:=by
    intro x hx;rw [uIcc_of_le hu.1] at hx
    have hxo:x∈Ico (0:ℝ) 1:=⟨hx.1,hx.2.trans_lt hu.2⟩
    have hxc:x∈Icc (0:ℝ) 1:=⟨hx.1,hxo.2.le⟩
    have one:(1-x)≠0:=sub_ne_zero.mpr hxo.2.ne'
    have gp: g x≠0:=(positive hxc).1.ne'
    apply (((((a.depthD x hxo).const_mul (-χ)).exp).fun_mul (a.seed x hxc)).fun_div
      ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)) one).congr_deriv
    rw [←identity x];unfold f;field_simp [one,gp] <;> ring
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=u) (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at eq
  have init:R 0=a.φ 0:=by simp [R,a.zeroDepth]
  have rel:R u=a.φ 0:=by rw [init] at eq;linarith
  have first:Real.exp (-χ*a.depth u)*a.φ u=a.φ 0*(1-u):=
    (div_eq_iff (sub_ne_zero.mpr hu.2.ne')).mp rel
  have nz:(a.φ 0)≠0:=(a.pos 0 (by norm_num)).ne'
  calc _=(Real.exp (-χ*a.depth u)*a.φ u)*a.φ u/(a.φ 0*a.φ 0):=by ring
       _=_:=by rw [first];field_simp [nz] <;> ring

def Data.moment (a:Data):ℝ:=∫u in (0:ℝ)..1,u*(1-u)*a.φ u/a.φ 0

theorem Data.lower (a:Data):1/6≤a.moment:=by
  have nz:0<a.φ 0:=a.pos 0 (by norm_num)
  have co:ContinuousOn (fun u:ℝ=>u*(1-u)*a.φ u/a.φ 0) (Icc (0:ℝ) 1):=
    (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul a.continuous).div_const _)
  have basic:Continuous (fun u:ℝ=>u*(1-u)):=by fun_prop
  have te:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (basic.intervalIntegrable ..) (co.intervalIntegrable_of_Icc zero_le_one)
    (fun u (hu:u∈Icc (0:ℝ) 1)=>show u*(1-u)≤u*(1-u)*a.φ u/a.φ 0 by
      rw [le_div_iff₀ nz]
      exact mul_le_mul_of_nonneg_left (a.increasing.monotoneOn (by norm_num) hu hu.1)
        (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)))
  have d (u:ℝ):HasDerivAt (fun v:ℝ=>v^2/2-v^3/3) (u*(1-u)) u:=by
    apply (((hasDerivAt_pow 2 u).div_const 2).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv
    ring
  have hq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun u _=>d u) (basic.intervalIntegrable ..)
  unfold moment;rw [hq] at te;norm_num at te ⊢;exact te

def Data.electricSlope (a:Data):ℝ:=7/5-χ*a.moment-χ/2

theorem Data.axial_negative (a:Data):a.electricSlope≤ -(1/5:ℝ):=by
  have h:=a.lower;unfold electricSlope χ;linarith

/-- Antisymmetric even-source value at the collision, from the
ungauged EJL numerator. It is strictly negative because the normalized
seed is at most its horizon value and has a strictly positive UV value. -/
def Data.oddValue (a:Data):ℝ:=
  -χ+(χ/2)*(-a.φ 0+2*(∫u in (0:ℝ)..1,a.φ u))
theorem Data.oddValue_negative (a:Data):a.oddValue<0:=by
  have n:=a.pos 0 (by norm_num)
  have bounds:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (a.continuous.intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun u (hu:u∈Icc (0:ℝ) 1)=>by
        rw [←a.normalized];exact a.increasing.monotoneOn hu (by norm_num) hu.2)
  norm_num at bounds;unfold oddValue χ;linarith

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
