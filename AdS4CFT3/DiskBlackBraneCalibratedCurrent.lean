import AdS4CFT3.DiskBlackBraneRelativeCurrent

/-!
# Local RT minimizer and quantitative uniqueness as a relative boundary current

The reference area is both a lower and an upper bound for the reference
current mass. The actual smooth calibration is an attained optimizer of
that dual problem. For an arbitrary compact change in a Borel occupied
region, its relative boundary current mass has a quadratic strictness gap.
This statement uses a space, a metric, and an explicitly computed RT
surface, not an assumed regularity theorem for minimizers.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem change_source_identity {M R ρ z θ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R)
    (Z : z∈exteriorHeight M) (p : θ∈Icc (0:ℝ) 1) :
    (θ-leafFill M R ρ z)*cylinderDivergence M R ρ z=|θ-leafFill M R ρ z| * |cylinderDivergence M R ρ z| := by
  rw [sub_mul,reference_source_min hM hr hx Z]
  exact fill_defect_identity hM hr hx Z p

theorem trueProbe_current_column {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) {φ ρ : ℝ} (hφ : φ∈Icc 0 (2*π)) (hx : ρ∈Icc B.a B.b) :
    (trueProbe M R).changeColumn B θ φ ρ=defectColumn B (θ φ) ρ := by
  apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le B.deep.le] at hz
  change (_-_)*(trueProbe M R).divergence φ ρ z=_
  rw [trueProbe_divergence hM hr (B.radial_mem hx) (B.exterior_mem hM hz)]
  exact change_source_identity hM hr (B.radial_mem hx) (B.exterior_mem hM hz) ((S.slices φ hφ).bound ρ hx z hz)

theorem trueProbe_current_ray {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) {φ : ℝ} (hφ : φ∈Icc 0 (2*π)) :
    (trueProbe M R).currentRay B θ φ=leafAnnulusRayArea M R B.a B.b+∫ρ in B.a..B.b,defectColumn B (θ φ) ρ := by
  unfold CylProbe.currentRay CylProbe.graphCurrent leafAnnulusRayArea
  congr 1
  · apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le B.radial.le] at hx
    exact true_graph_flux hM hr (B.radial_mem hx) φ
  · apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le B.radial.le] at hx
    exact trueProbe_current_column B hM hr S hφ hx

theorem trueProbe_current_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : BorelOccupation B θ) : (trueProbe M R).CurrentIntegrable B θ := by
  let O := S.finiteCalibration hM hr
  let V := S.finiteMismatch hM hr
  refine ⟨?_,?_,?_,?_⟩
  · intro φ _; apply (graph_area_integrable B hM hr).congr; intro x hx; rw [uIoc_of_le B.radial.le] at hx
    exact (true_graph_flux hM hr (B.radial_mem (Ioc_subset_Icc_self hx)) φ).symm
  · intro φ hφ x hx
    have C : ContinuousOn (fun z=>|cylinderDivergence M R x z|) (uIcc B.lower B.upper) := by
      rw [uIcc_of_le B.deep.le]; exact (cylinderDivergence_cont_z.mono (fun _ h=>B.exterior_mem hM h)).abs
    apply ((V.depth φ hφ x hx).mul_continuousOn C).congr
    intro z hz; rw [uIoc_of_le B.deep.le] at hz; have H := Ioc_subset_Icc_self hz
    change _=(_-_)*(trueProbe M R).divergence φ x z
    rw [trueProbe_divergence hM hr (B.radial_mem hx) (B.exterior_mem hM H)]
    exact (change_source_identity hM hr (B.radial_mem hx) (B.exterior_mem hM H) (S.bounds φ hφ x hx z H)).symm
  · intro φ hφ; apply (defect_column_integrable B hM hr (O.slices φ hφ)).congr
    intro x hx; rw [uIoc_of_le B.radial.le] at hx; exact (trueProbe_current_column B hM hr O hφ (Ioc_subset_Icc_self hx)).symm
  · apply (intervalIntegrable_const.add (defect_total_integrable B hM hr O)).congr
    intro φ hφ; rw [uIoc_of_le (show (0:ℝ)≤2*π by positivity)] at hφ
    exact (trueProbe_current_ray B hM hr O (Ioc_subset_Icc_self hφ)).symm

theorem trueProbe_current_exact {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : BorelOccupation B θ) : (trueProbe M R).currentScore B θ=2*π*leafAnnulusRayArea M R B.a B.b+totalVolumeDefect B θ := by
  have O := S.finiteCalibration hM hr
  have E := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=2*π) (fun φ h=>trueProbe_current_ray B hM hr O
    (by rwa [uIcc_of_le (show (0:ℝ)≤2*π by positivity)] at h))
  change _=∫φ in 0..2*π,leafAnnulusRayArea M R B.a B.b+(∫ρ in B.a..B.b,defectColumn B (θ φ) ρ) at E
  rw [intervalIntegral.integral_add intervalIntegrable_const (defect_total_integrable B hM hr O),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at E; exact E

theorem trueProbe_current_bound {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : BorelOccupation B θ) (fin : BddAbove (currentScores B θ)) :
    2*π*leafAnnulusRayArea M R B.a B.b+totalVolumeDefect B θ≤relativeCurrentMass B θ := by
  rw [←trueProbe_current_exact B hM hr S]
  exact le_csSup fin ⟨trueProbe M R,trueProbe_admissible B hM hr,trueProbe_current_integrable B hM hr S,rfl⟩

end AdS4CFT3.DiskThermal.BlackBrane
