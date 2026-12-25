import AdS4CFT3.ThermalHairHomogeneousBaseUVInverseLogProfile
import AdS4CFT3.ThermalHairHomogeneousCompactBFNormalFromValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Units

/-! # Genuine moving reciprocal BF logarithm profile

In u=(R(s)/r)², 2 L(r)=2 log(R(s)/μ)−log u.
Take a smooth local UV reciprocal profile W for the base
parameter. The moving coefficient is the exact bounded
Banach algebra expression
       W * (1+(2 log(R(s)/μ)−2 log(R(t)/μ)) W)⁻¹.
The denominator equals one at the base and remains a
unit in a neighborhood. This constructs its genuine
ordinary first jet and zero UV terminal, rather than
postulating independent differentiability of 1/L.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

def movingUVLogShift (R:ℝ→ℝ) (μ t s:ℝ):ℝ:=
  2*Real.log (R s/μ)-2*Real.log (R t/μ)

def movingInverseLogDenominator (R:ℝ→ℝ) (μ t:ℝ) (W:C(PhysicalCompactInterval,ℂ)) (s:ℝ):
    C(PhysicalCompactInterval,ℂ):=1+movingUVLogShift R μ t s • W

def movingInverseLogPath (R:ℝ→ℝ) (μ t:ℝ) (W:C(PhysicalCompactInterval,ℂ)) (s:ℝ):
    C(PhysicalCompactInterval,ℂ):=W*Ring.inverse (movingInverseLogDenominator R μ t W s)

theorem movingUVLogShift_differentiable
    {R:ℝ→ℝ} {μ t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (mp:0<μ):
    DifferentiableAt ℝ (movingUVLogShift R μ t) t:=by
  have DL:HasDerivAt (Real.log ∘ (fun s=>R s/μ)) ((R t/μ)⁻¹*(δR/μ)) t:=
    (Real.hasDerivAt_log (div_pos Rp mp).ne').comp t (D.div_const μ)
  exact ((DL.const_mul 2).sub_const (2*Real.log (R t/μ))).differentiableAt

theorem movingInverseLogDenominator_base (R:ℝ→ℝ) (μ t:ℝ) (W:C(PhysicalCompactInterval,ℂ)):
    movingInverseLogDenominator R μ t W t=1:=by
  unfold movingInverseLogDenominator movingUVLogShift
  rw [sub_self]
  ext u
  change (1:ℂ)+(0:ℝ) • W u=1
  simp [Complex.real_smul]

theorem movingInverseLogPath_base (R:ℝ→ℝ) (μ t:ℝ) (W:C(PhysicalCompactInterval,ℂ)):
    movingInverseLogPath R μ t W t=W:=by
  simp [movingInverseLogPath,movingInverseLogDenominator_base,Ring.inverse_one]

theorem movingInverseLogDenominator_differentiable
    {R:ℝ→ℝ} {μ t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (mp:0<μ)
    (W:C(PhysicalCompactInterval,ℂ)):
    DifferentiableAt ℝ (movingInverseLogDenominator R μ t W) t:=
  (differentiableAt_const _).add ((movingUVLogShift_differentiable D Rp mp).smul (differentiableAt_const W))

theorem movingInverseLogPath_differentiable
    {R:ℝ→ℝ} {μ t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (mp:0<μ)
    (W:C(PhysicalCompactInterval,ℂ)):
    DifferentiableAt ℝ (movingInverseLogPath R μ t W) t:=by
  have U:IsUnit (movingInverseLogDenominator R μ t W t):=by rw [movingInverseLogDenominator_base];exact isUnit_one
  exact (differentiableAt_const W).mul ((movingInverseLogDenominator_differentiable D Rp mp W).inverse U)

theorem movingInverseLogPath_nearby_units
    {R:ℝ→ℝ} {μ t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (mp:0<μ)
    (W:C(PhysicalCompactInterval,ℂ)):
    ∀ᶠ s in 𝓝 t,IsUnit (movingInverseLogDenominator R μ t W s):=by
  have E:=movingInverseLogDenominator_differentiable D Rp mp W
  have U:IsUnit (movingInverseLogDenominator R μ t W t):=by rw [movingInverseLogDenominator_base];exact isUnit_one
  exact E.continuousAt.eventually (Units.isOpen.mem_nhds U)

theorem movingInverseLogPath_apply (R:ℝ→ℝ) (μ t:ℝ) (W:C(PhysicalCompactInterval,ℂ))
    {s:ℝ} (H:IsUnit (movingInverseLogDenominator R μ t W s)) (u:PhysicalCompactInterval):
    movingInverseLogPath R μ t W s u=W u*(1+(movingUVLogShift R μ t s:ℂ)*W u)⁻¹:=by
  let E:=ContinuousMap.evalAlgHom ℝ ℂ u
  have J:=H.map_ringInverse E
  unfold movingInverseLogPath
  change W u*(Ring.inverse (movingInverseLogDenominator R μ t W s)) u=_
  change (Ring.inverse (movingInverseLogDenominator R μ t W s)) u=
    Ring.inverse (movingInverseLogDenominator R μ t W s u) at J
  rw [J,Ring.inverse_eq_inv]
  congr 1

theorem actual_moving_inverseLog_profile
    {R:ℝ→ℝ} {μ t δR ε:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (mp:0<μ)
    (ep:0<ε) (A:Real.log ε<2*Real.log (R t/μ)):
    ∃Q:PhysicalMovingProfilePath t,
      (∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) ε,u≤1→
        Q.path s (clampedPhysicalCompactCoordinate u)=
          (((2*Real.log (R s/μ)-Real.log u)⁻¹:ℝ):ℂ))∧
      (∀ᶠ s in 𝓝 t,Q.terminal s=0):=by
  let W:=baseUVInverseLogProfile ep A
  let K:=movingInverseLogPath R μ t W
  have KD:=movingInverseLogPath_differentiable D Rp mp W
  have K0:K t=W:=movingInverseLogPath_base R μ t W
  let Q:PhysicalMovingProfilePath t:={
    path:=K
    jet:=deriv K t
    parameter:=KD.hasDerivAt
    radial:=by
      intro u U
      rw [K0]
      exact (frozen_baseUVInverseLogProfile_radial_jet ep A U).differentiableAt
    rate:=by
      rw [K0]
      exact frozen_baseUVInverseLogProfile_radial_rate ep A }
  refine ⟨Q,?_,?_⟩
  · filter_upwards [movingInverseLogPath_nearby_units D Rp mp W] with s HS u U hu
    change K s (clampedPhysicalCompactCoordinate u)=_
    rw [movingInverseLogPath_apply R μ t W HS,
      baseUVInverseLogProfile_apply ep A ⟨U.1.le,hu⟩,baseUVInverseLog_eq U.1 U.2.le]
    have n:(2*Real.log (R t/μ)-Real.log u)≠0:=
      (sub_pos.mpr ((Real.log_lt_log U.1 U.2).trans A)).ne'
    have nC:((2*Real.log (R t/μ)-Real.log u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr n
    let a:ℂ:=((2*Real.log (R t/μ)-Real.log u:ℝ):ℂ)
    let b:ℂ:=((2*Real.log (R s/μ)-Real.log u:ℝ):ℂ)
    simp only [Complex.ofReal_inv]
    change a⁻¹*(1+(movingUVLogShift R μ t s:ℂ)*a⁻¹)⁻¹=b⁻¹
    have sh:(movingUVLogShift R μ t s:ℂ)=b-a:=by
      unfold movingUVLogShift a b
      rw [←Complex.ofReal_sub]
      congr 1
      ring
    rw [sh,show 1+(b-a)*a⁻¹=b*a⁻¹ by field_simp [show a≠0 from nC];ring,
      mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel₀ (show a≠0 from nC),one_mul]
  · filter_upwards [movingInverseLogPath_nearby_units D Rp mp W] with s HS
    change K s physicalCompactUV=0
    rw [movingInverseLogPath_apply R μ t W HS,baseUVInverseLogProfile_uv ep A,zero_mul]

#print axioms actual_moving_inverseLog_profile
end AdS4CFT3.Scalar.Thermal.Homogeneous
