import AdS4CFT3.DiskBlackBraneQuantitativeLayer

/-!
# Quantitative rigidity against arbitrary static bulk occupations

For a fixed compact exterior annulus with the reference wall trace,
write V=∫|θ−χ_leaf| dφ dρ dz for the coordinate symmetric-difference
volume. The full relative weighted perimeter exceeds the true RT area
by at least c V²/[4·2π(b−a)], with an explicitly positive stiffness
c=a·min(n_z)·2/z_max⁴. In particular equality forces V=0 and any
sequence whose perimeter excess vanishes converges in this L¹ volume.
This is local away from the conformal rim and the horizon, not a claim
of a uniform positive constant on the whole uncut bulk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def rayMismatchMass {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) (φ : ℝ) :=
  ∫ρ in B.a..B.b,layerMass B (θ φ) ρ
def bulkMismatchMass {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) := ∫φ in 0..2*π,rayMismatchMass B θ φ
def annularCoordinateArea {M R : ℝ} (B : ExteriorBox M R) := 2*π*(B.b-B.a)

structure FiniteMismatch {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Prop where
  depth : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,IntervalIntegrable (layerMismatch M R (θ φ) ρ) volume B.lower B.upper
  radial : ∀φ∈Icc 0 (2*π),IntervalIntegrable (layerMass B (θ φ)) volume B.a B.b
  angular : IntervalIntegrable (rayMismatchMass B θ) volume 0 (2*π)

theorem annularCoordinateArea_pos {M R : ℝ} (B : ExteriorBox M R) : 0<annularCoordinateArea B :=
  mul_pos (by positivity) (sub_pos.mpr B.radial)

theorem bulkMismatchMass_nonneg {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : 0≤bulkMismatchMass B θ := by
  apply intervalIntegral.integral_nonneg (show (0:ℝ)≤2*π by positivity)
  intro φ _; apply intervalIntegral.integral_nonneg B.radial.le
  intro ρ _; exact intervalIntegral.integral_nonneg B.deep.le (fun z _=>abs_nonneg _)

theorem integrated_volume_support {M R ν : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hp : 0<ν)
    (floor : ∀ρ∈Icc B.a B.b,ν≤leafNormalZ M R ρ) {θ : ℝ→ℝ→ℝ→ℝ} (S : CylinderOccupation B θ)
    (V : FiniteMismatch B θ) (k : ℝ) :
    boxStiffness B ν*(k*bulkMismatchMass B θ-annularCoordinateArea B*k^2)≤totalVolumeDefect B θ := by
  let C := boxStiffness B ν
  let d := B.b-B.a
  have A (φ : ℝ) (hφ : φ∈Icc 0 (2*π)) :
      C*(k*rayMismatchMass B θ φ-d*k^2)≤∫ρ in B.a..B.b,defectColumn B (θ φ) ρ := by
    have mI := V.radial φ hφ
    have Q := intervalIntegral.integral_mono_on B.radial.le (((mI.const_mul k).sub intervalIntegrable_const).const_mul C)
      (defect_column_integrable B hM hr (S.slices φ hφ))
      (fun ρ hx=>layer_affine_defect B hM hr hp floor (S.slices φ hφ) hx (V.depth φ hφ ρ hx) k)
    change (∫ρ in B.a..B.b,C*(k*layerMass B (θ φ) ρ-k^2))≤_ at Q
    rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (mI.const_mul k) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at Q
  have G := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity)
    (((V.angular.const_mul k).sub intervalIntegrable_const).const_mul C) (defect_total_integrable B hM hr S) A
  change (∫φ in 0..2*π,C*(k*rayMismatchMass B θ φ-d*k^2))≤totalVolumeDefect B θ at G
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (V.angular.const_mul k) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at G
  change C*(k*(∫φ in 0..2*π,rayMismatchMass B θ φ)-2*π*d*k^2)≤_
  rwa [mul_assoc (2*π) d]

theorem quadratic_bulk_defect {M R ν : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hp : 0<ν)
    (floor : ∀ρ∈Icc B.a B.b,ν≤leafNormalZ M R ρ) {θ : ℝ→ℝ→ℝ→ℝ} (S : CylinderOccupation B θ)
    (V : FiniteMismatch B θ) :
    boxStiffness B ν*(bulkMismatchMass B θ)^2/(4*annularCoordinateArea B)≤totalVolumeDefect B θ := by
  let m := bulkMismatchMass B θ
  let A := annularCoordinateArea B
  have G := integrated_volume_support B hM hr hp floor S V (m/(2*A))
  exact le_trans (le_of_eq (by change _=boxStiffness B ν*(m/(2*A)*m-A*(m/(2*A))^2)
                               change boxStiffness B ν*m^2/(4*A)=_
                               field_simp [(annularCoordinateArea_pos B).ne',show A≠0 from (annularCoordinateArea_pos B).ne'] <;> ring)) G

theorem universal_compact_stability {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    ∃c>0,∀θ : ℝ→ℝ→ℝ→ℝ,CylinderOccupation B θ → FiniteMismatch B θ → BddAbove (fluxScores B θ) →
      c*(bulkMismatchMass B θ)^2≤relativeDualPerimeter B θ-2*π*leafAnnulusRayArea M R B.a B.b := by
  obtain ⟨ν,hp,F⟩ := compact_normal_floor B hM hr
  let c := boxStiffness B ν/(4*annularCoordinateArea B)
  have cp : 0<c := div_pos (boxStiffness_pos B hp) (mul_pos (by norm_num) (annularCoordinateArea_pos B))
  refine ⟨c,cp,?_⟩
  intro θ S V fin
  have Q := quadratic_bulk_defect B hM hr hp F S V
  have K := unrestricted_dual_perimeter_bound B hM hr S fin
  have eq : c*(bulkMismatchMass B θ)^2=boxStiffness B ν*(bulkMismatchMass B θ)^2/(4*annularCoordinateArea B) := by dsimp [c]; ring
  linarith only [eq,Q,K]

theorem unrestricted_rigidity_volume {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R)
    {θ : ℝ→ℝ→ℝ→ℝ} (S : CylinderOccupation B θ) (V : FiniteMismatch B θ) (finitePerimeter : BddAbove (fluxScores B θ))
    (attain : relativeDualPerimeter B θ=2*π*leafAnnulusRayArea M R B.a B.b) : bulkMismatchMass B θ=0 := by
  obtain ⟨c,cp,K⟩ := universal_compact_stability B hM hr
  have Q := K θ S V finitePerimeter
  rw [attain,sub_self] at Q
  by_contra n
  exact Q.not_gt (mul_pos cp (sq_pos_of_ne_zero n))

#print axioms universal_compact_stability
#print axioms unrestricted_rigidity_volume
end AdS4CFT3.DiskThermal.BlackBrane
