import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Construct the compact gravity path by bounded Banach profile algebra

The coefficients of the actual original compact gravity
formula are bounded after cutting off the irrelevant UV
endpoint. On u≥1/4 these are the literal u and 1/√u.
The radial compact derivative path m_u, mass and physical
lapse path have ordinary Banach derivatives; multiplication
and ordinary scalar radius jets construct the gravity path,
so there is no independent assumed K parameter derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

def compactUProfile:C(PhysicalCompactInterval,ℂ):=
  ⟨fun u=>(u.1:ℂ),Complex.continuous_ofReal.comp continuous_subtypeVal⟩

def compactInverseSqrtProfile:C(PhysicalCompactInterval,ℂ):=
  ⟨fun u=>((1/Real.sqrt (max (1/4:ℝ) u.1):ℝ):ℂ),by
    apply Complex.continuous_ofReal.comp
    exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_subtypeVal))
      (fun u=>(Real.sqrt_pos.2 ((by norm_num:0<(1/4:ℝ)).trans_le (le_max_left _ _))).ne')⟩

theorem compactUProfile_apply {u:ℝ} (U:u∈Icc (0:ℝ) 1):
    compactUProfile (clampedPhysicalCompactCoordinate u)=(u:ℂ):=by
  change ((max 0 (min u 1):ℝ):ℂ)=(u:ℂ)
  rw [min_eq_left U.2,max_eq_right U.1]

theorem compactInverseSqrtProfile_apply {u:ℝ} (U:u∈Icc (1/4:ℝ) 1):
    compactInverseSqrtProfile (clampedPhysicalCompactCoordinate u)=((1/Real.sqrt u:ℝ):ℂ):=by
  have up:0≤u:=(by norm_num:0≤(1/4:ℝ)).trans U.1
  change ((1/Real.sqrt (max (1/4:ℝ) (max 0 (min u 1))):ℝ):ℂ)=_
  rw [min_eq_left U.2,max_eq_right up,max_eq_right U.1]

def compactGravityProfilePath
    (R:ℝ→ℝ) (M M₁ D:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ):C(PhysicalCompactInterval,ℂ):=
  D s*((2*R s:ℝ) • compactInverseSqrtProfile+
    (2/(R s)^2:ℝ) • (compactUProfile*(M s+2*compactUProfile*M₁ s)))

theorem compactGravityProfilePath_differentiable
    {R:ℝ→ℝ} {t δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    {M M₁ D:ℝ→C(PhysicalCompactInterval,ℂ)}
    (HM:DifferentiableAt ℝ M t) (HM₁:DifferentiableAt ℝ M₁ t) (HD:DifferentiableAt ℝ D t):
    DifferentiableAt ℝ (compactGravityProfilePath R M M₁ D) t:=by
  have K₀:=((DR.const_mul 2).differentiableAt.smul (differentiableAt_const compactInverseSqrtProfile))
  have K₁:DifferentiableAt ℝ (fun s:ℝ=>2/(R s)^2) t:=
    (hasDerivAt_const t (2:ℝ)).differentiableAt.div (DR.fun_pow 2).differentiableAt (pow_ne_zero 2 Rp.ne')
  have P:DifferentiableAt ℝ (fun s=>compactUProfile*(M s+2*compactUProfile*M₁ s)) t:=
    (differentiableAt_const compactUProfile).mul
      (HM.add ((differentiableAt_const (2*compactUProfile)).mul HM₁))
  exact HD.mul (K₀.add (K₁.smul P))

theorem compactGravityProfilePath_apply
    (R:ℝ→ℝ) (M M₁ D:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ) {u:ℝ}
    (U:u∈Icc (1/4:ℝ) 1):
    compactGravityProfilePath R M M₁ D s (clampedPhysicalCompactCoordinate u)=
      D s (clampedPhysicalCompactCoordinate u)*
      ((2*R s/Real.sqrt u:ℝ)+((2*u/(R s)^2:ℝ):ℂ)*
        (M s (clampedPhysicalCompactCoordinate u)+2*(u:ℂ)*M₁ s (clampedPhysicalCompactCoordinate u))):=by
  unfold compactGravityProfilePath
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    Complex.real_smul]
  rw [show (2:C(PhysicalCompactInterval,ℂ)) (clampedPhysicalCompactCoordinate u)=(2:ℂ) from rfl]
  rw [compactUProfile_apply ⟨(by norm_num:0≤(1/4:ℝ)).trans U.1,U.2⟩,compactInverseSqrtProfile_apply U]
  push_cast
  ring

#print axioms compactGravityProfilePath_differentiable
#print axioms compactGravityProfilePath_apply
end AdS4CFT3.Scalar.Thermal.Homogeneous
