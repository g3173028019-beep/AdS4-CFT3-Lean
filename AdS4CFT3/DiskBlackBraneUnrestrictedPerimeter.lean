import AdS4CFT3.DiskBlackBraneDualCylinderPerimeter

/-!
# RT area bound for unrestricted finite-perimeter occupations in a fixed box

For the prescribed wall trace, the full three-dimensional relative dual
perimeter dominates the geometric area of the true disk *plus* an explicit
bulk error. The competitor has no geometry assumption whatsoever: it may
have holes, handles, disconnected components, infinitely many folds or
no chosen surface parametrization. The statement uses the flux-supremum
definition of perimeter; a smooth-surface/GMT identification is separate.
Finite iterated integrals are stated explicitly for arbitrary occupancies.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure CylinderOccupation {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Prop where
  slices : ∀φ∈Icc 0 (2*π),SliceOccupation B (θ φ)
  angularFinite : IntervalIntegrable (fun φ=>(∫ρ in B.a..B.b,fillColumn B (θ φ) ρ)-
    cylinderWallFlux B (horizontalFlow M R) (verticalFlow M R)) volume 0 (2*π)

def totalVolumeDefect {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) :=
  ∫φ in 0..2*π,∫ρ in B.a..B.b,defectColumn B (θ φ) ρ

theorem trueProbe_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) : (trueProbe M R).IntegrableFor B θ := by
  constructor
  · intro φ hφ ρ hx
    apply ((S.slices φ hφ).sliceFinite ρ hx).congr
    intro z hz; rw [uIoc_of_le B.deep.le] at hz
    exact congrArg (fun d=>θ φ ρ z*d) (trueProbe_divergence hM hr (B.radial_mem hx) (B.exterior_mem hM (Ioc_subset_Icc_self hz)) φ).symm
  · intro φ hφ
    apply (S.slices φ hφ).radialFinite.congr
    intro ρ hx; rw [uIoc_of_le B.radial.le] at hx
    exact (trueProbe_column B hM hr (Ioc_subset_Icc_self hx) θ φ).symm
  · apply S.angularFinite.congr
    intro φ _; exact (trueProbe_score_slice B hM hr θ φ).symm

theorem volume_defect_nonneg {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : 0≤totalVolumeDefect B θ := by
  apply intervalIntegral.integral_nonneg (show (0:ℝ)≤2*π by positivity)
  intro φ _
  apply intervalIntegral.integral_nonneg B.radial.le
  intro ρ _
  exact intervalIntegral.integral_nonneg B.deep.le (fun z _=>mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem trueProbe_score_exact {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) : (trueProbe M R).score B θ=2*π*leafAnnulusRayArea M R B.a B.b+totalVolumeDefect B θ := by
  let A := leafAnnulusRayArea M R B.a B.b
  let W := (trueProbe M R).rayScore B θ
  let E (φ : ℝ) := ∫ρ in B.a..B.b,defectColumn B (θ φ) ρ
  have J (φ : ℝ) (hφ : φ∈Icc 0 (2*π)) : W φ-A=E φ := by
    have Q := mask_flux_excess B hM hr (S.slices φ hφ)
    change (trueProbe M R).rayScore B θ φ-_=_; rw [trueProbe_score_slice B hM hr]
    change _=A+E φ at Q; linarith only [Q]
  have H := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=2*π) (fun φ hx=>J φ (by rwa [uIcc_of_le (show (0:ℝ)≤2*π by positivity)] at hx))
  change (∫φ in 0..2*π,W φ-A)=∫φ in 0..2*π,E φ at H
  rw [intervalIntegral.integral_sub (trueProbe_integrable B hM hr S).total intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  change (∫φ in 0..2*π,W φ)=2*π*A+∫φ in 0..2*π,E φ
  linarith only [H]

theorem certified_budget_lower {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) {P : ℝ} (budget : P∈upperBounds (fluxScores B θ)) :
    2*π*leafAnnulusRayArea M R B.a B.b+totalVolumeDefect B θ≤P := by
  rw [←trueProbe_score_exact B hM hr S]
  exact budget ⟨trueProbe M R,trueProbe_admissible B hM hr,trueProbe_integrable B hM hr S,rfl⟩

theorem unrestricted_dual_perimeter_bound {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) (finitePerimeter : BddAbove (fluxScores B θ)) :
    2*π*leafAnnulusRayArea M R B.a B.b+totalVolumeDefect B θ≤relativeDualPerimeter B θ := by
  rw [←trueProbe_score_exact B hM hr S]
  exact le_csSup finitePerimeter ⟨trueProbe M R,trueProbe_admissible B hM hr,trueProbe_integrable B hM hr S,rfl⟩

theorem unrestricted_geometric_minimum {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) (finitePerimeter : BddAbove (fluxScores B θ)) :
    2*π*leafAnnulusRayArea M R B.a B.b≤relativeDualPerimeter B θ := by
  have Q := unrestricted_dual_perimeter_bound B hM hr S finitePerimeter
  linarith only [Q,volume_defect_nonneg B θ]

#print axioms unrestricted_dual_perimeter_bound
end AdS4CFT3.DiskThermal.BlackBrane
