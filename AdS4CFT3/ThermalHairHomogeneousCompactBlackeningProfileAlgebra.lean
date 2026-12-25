import AdS4CFT3.ThermalHairHomogeneousCompactGravityProfileAlgebra
import AdS4CFT3.ThermalHairHomogeneousPhysicalCompactHorizonMotion

/-! # Construct the actual compact blackening from original mass profile

The physical blackening in u=(R/r)² is
  F=R²/u−1−2√u m/R.
On the nonsingular near-horizon band all coefficients
are continuous and bounded after an irrelevant cutoff
away from u=1. Ordinary Banach differentiability of the
actual mass profile and radius gives the true compact
blackening first jet. At u=1 the literal horizon mass
relation makes the true terminal exactly zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

def compactInverseUProfile:C(PhysicalCompactInterval,ℂ):=
  ⟨fun u=>((1/max (1/4:ℝ) u.1:ℝ):ℂ),by
    apply Complex.continuous_ofReal.comp
    have C:Continuous (fun u:PhysicalCompactInterval=>max (1/4:ℝ) u.1):=continuous_const.max continuous_subtypeVal
    exact (continuous_const : Continuous (fun _ : PhysicalCompactInterval=>(1:ℝ))).div C
      (fun u=>((by norm_num:0<(1/4:ℝ)).trans_le (le_max_left _ _)).ne')⟩

def compactSqrtProfile:C(PhysicalCompactInterval,ℂ):=
  ⟨fun u=>(Real.sqrt u.1:ℂ),Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp continuous_subtypeVal)⟩

theorem compactInverseUProfile_apply {u:ℝ} (U:u∈Icc (1/4:ℝ) 1):
    compactInverseUProfile (clampedPhysicalCompactCoordinate u)=((1/u:ℝ):ℂ):=by
  have up:0≤u:=(by norm_num:0≤(1/4:ℝ)).trans U.1
  change ((1/max (1/4:ℝ) (max 0 (min u 1)):ℝ):ℂ)=_
  rw [min_eq_left U.2,max_eq_right up,max_eq_right U.1]

theorem compactSqrtProfile_apply {u:ℝ} (U:u∈Icc (0:ℝ) 1):
    compactSqrtProfile (clampedPhysicalCompactCoordinate u)=(Real.sqrt u:ℂ):=by
  change (Real.sqrt (max 0 (min u 1)):ℂ)=_
  rw [min_eq_left U.2,max_eq_right U.1]

def compactBlackeningProfilePath
    (R:ℝ→ℝ) (M:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ):C(PhysicalCompactInterval,ℂ):=
  ((R s)^2:ℝ) • compactInverseUProfile-1-(2/(R s):ℝ) • (compactSqrtProfile*M s)

theorem compactBlackeningProfilePath_differentiable
    {R:ℝ→ℝ} {t δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    {M:ℝ→C(PhysicalCompactInterval,ℂ)} (HM:DifferentiableAt ℝ M t):
    DifferentiableAt ℝ (compactBlackeningProfilePath R M) t:=by
  have F₁:=((DR.fun_pow 2).differentiableAt.smul (differentiableAt_const compactInverseUProfile))
  have F₂:DifferentiableAt ℝ (fun s=>2/R s) t:=
    (hasDerivAt_const t (2:ℝ)).differentiableAt.div DR.differentiableAt Rp.ne'
  have F₃: DifferentiableAt ℝ (fun s=>compactSqrtProfile*M s) t:=
    (differentiableAt_const compactSqrtProfile).mul HM
  exact (F₁.sub (differentiableAt_const _)).sub (F₂.smul F₃)

theorem compactBlackeningProfilePath_apply
    (R:ℝ→ℝ) (M:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ) {u:ℝ}
    (U:u∈Icc (1/4:ℝ) 1):
    compactBlackeningProfilePath R M s (clampedPhysicalCompactCoordinate u)=
      (((R s)^2/u-1:ℝ):ℂ)-((2*Real.sqrt u/R s:ℝ):ℂ)*M s (clampedPhysicalCompactCoordinate u):=by
  unfold compactBlackeningProfilePath
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,Complex.real_smul]
  rw [show (1:C(PhysicalCompactInterval,ℂ)) (clampedPhysicalCompactCoordinate u)=(1:ℂ) from rfl,
    compactInverseUProfile_apply U,compactSqrtProfile_apply ⟨(by norm_num:0≤(1/4:ℝ)).trans U.1,U.2⟩]
  push_cast
  ring

theorem compactBlackeningProfilePath_horizon_zero
    (R:ℝ→ℝ) (M:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ) (Rp:0<R s)
    (H:M s physicalCompactHorizon=((R s*((R s)^2-1)/2:ℝ):ℂ)):
    compactBlackeningProfilePath R M s physicalCompactHorizon=0:=by
  rw [physicalCompactHorizon,compactBlackeningProfilePath_apply _ _ _ (by norm_num : (1:ℝ)∈Icc (1/4:ℝ) 1)]
  rw [←physicalCompactHorizon,H]
  norm_num
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Rp.ne'] <;> ring

#print axioms compactBlackeningProfilePath_differentiable
#print axioms compactBlackeningProfilePath_horizon_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
