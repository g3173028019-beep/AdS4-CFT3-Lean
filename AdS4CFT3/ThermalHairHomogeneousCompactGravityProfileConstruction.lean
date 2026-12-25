import AdS4CFT3.ThermalHairHomogeneousCompactGravityProfileAlgebra
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactGravityFormula
import AdS4CFT3.ThermalHairHomogeneousMovingCompactHorizonFromAreal
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakGravityComplexLimits

/-! # Construct the genuine K terminal profile from original compact mass/normal/lapse data

Only a fixed nonsingular band u∈[1/4,1] is needed for the
physical horizon. The original first-order mass, compact
mass normal and actual lapse have Banach differentiable
profiles on that band. The literal gravity formula gives
the true K=D F_r compact profile by bounded algebra.
Continuity of the moving radius ensures that the entire
nearby exterior r∈(R(s),3R(t)/2) lies in this band. Frozen
compact smoothness follows from actual base physical radial
gravity differentiability. Thus the terminal profile
is constructed, not an independently postulated K datum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure CompactHorizonBandProfile (t:ℝ) (F:ℝ→ℝ→ℝ) where
  path : ℝ→C(PhysicalCompactInterval,ℂ)
  jet : C(PhysicalCompactInterval,ℂ)
  parameter : HasDerivAt path jet t
  represents : ∀ᶠ s in 𝓝 t,∀u∈Icc (1/4:ℝ) 1,path s (clampedPhysicalCompactCoordinate u)=(F s u:ℂ)

theorem moving_areal_horizon_band
    {R:ℝ→ℝ} {t:ℝ} (D:ContinuousAt R t) (Rp:0<R t):
    ∀ᶠ s in 𝓝 t,0<R s∧∀r∈Ioo (R s) (3*R t/2),
      physicalArealCompactCoordinate (R s) r∈Icc (1/4:ℝ) 1:=by
  have h:(3/4:ℝ)*R t<R t:=by linarith
  filter_upwards [D.eventually (Ioi_mem_nhds h)] with s H
  have rs:0<R s:=by linarith
  refine ⟨rs,?_⟩
  intro r hr
  have rr:=rs.trans hr.1
  have U:=physicalArealCompact_mem rs hr.1
  have p:(1/2:ℝ)<R s/r:=by
    apply (lt_div_iff₀ rr).mpr
    linarith only [H,hr.2]
  refine ⟨?_,U.2.le⟩
  unfold physicalArealCompactCoordinate
  nlinarith [sq_nonneg (R s/r-(1/2:ℝ))]

theorem actual_compact_original_gravity_profile_exists
    {γ lam μ t h:ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h)
      R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    {I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)}
    (C:LegacyQuarticCanonicalResponse I)
    (M:CompactHorizonBandProfile t m) (M₁:CompactHorizonBandProfile t dm)
    (D:CompactHorizonBandProfile t (fun s u=>Real.exp (-(χ s u)))):
    ∃K:LocalMovingHorizonProfile t R
      (fun s r=>(legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)),
      K.path=compactGravityProfilePath R M.path M₁.path D.path:=by
  let K:=compactGravityProfilePath R M.path M₁.path D.path
  let F:=fun s r=>(legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)
  have KD:DifferentiableAt ℝ K t:=compactGravityProfilePath_differentiable DR Rp
    M.parameter.differentiableAt M₁.parameter.differentiableAt D.parameter.differentiableAt
  have B:R t<3*R t/2:=by linarith
  have H:∀ᶠ s in 𝓝 t,∀r∈Ioo (R s) (3*R t/2),
      F s r=K s (movingPhysicalCompactCoordinate R s r):=by
    filter_upwards [moving_areal_horizon_band DR.continuousAt Rp,
      M.represents,M₁.represents,D.represents,Q.mass.radial] with s HS HM HM₁ HD Hm
    intro r hr
    let u:=physicalArealCompactCoordinate (R s) r
    have U:=HS.2 r hr
    have Ui:=physicalArealCompact_mem HS.1 hr.1
    have K0:=legacy_compact_areal_gravity_formula (χ:=χ) HS.1 hr.1 (Hm u Ui)
    change (legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)=
      K s (clampedPhysicalCompactCoordinate u)
    unfold K
    rw [compactGravityProfilePath_apply _ _ _ _ _ U,HM u U,HM₁ u U,HD u U]
    unfold legacyOriginalGravity
    rw [K0]
    push_cast
    ring
  have Fd:∀r>R t,DifferentiableAt ℝ (F t) r:=fun r hr=>
    (C.actual_weak_gravity_complex_radial_jet hr).differentiableAt
  obtain ⟨L,e,_⟩:=localMovingHorizonProfile_of_areal Rp B KD.hasDerivAt H Fd
  exact ⟨L,e⟩

#print axioms moving_areal_horizon_band
#print axioms actual_compact_original_gravity_profile_exists
end AdS4CFT3.Scalar.Thermal.Homogeneous
