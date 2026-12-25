import AdS4CFT3.DiskQESAngularContinuousRadialCapacityThreshold

/-!
# Exact one-dimensional physical entropy infimum for arbitrary radial affine source

The actual natural weighted current has the true
nonlinear complementary-area density
  (1−sqrt(1−σ(t)))/t²
where σ(t)=t²J(t)²/p(t). Integrating over the full
physical angular circle produces the exact factor
2π. For every nonsupercritical prescribed radial
source the original full periodic generalized
entropy infimum is precisely minus this radial
integral divided by ε. This includes the actual
critical case without any original primal surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def radialPhysicalDualDensity (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  (1-sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t)))/t^2

theorem actual_radial_dual_density_ae {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    actualWeakAreaDualDensity (generalRadialNaturalCurrent S eps)=ᵐ[diskMeasure]
      (fun x=>radialPhysicalDualDensity eps F x.1) := by
  filter_upwards [general_radial_natural_current_gap S eps] with x G
  unfold actualWeakAreaDualDensity exactAreaDualDensity radialPhysicalDualDensity
  change (1-sqrt (actualWeakDualGap (generalRadialNaturalCurrent S eps) x))/x.1^2=_
  rw [G]

theorem actual_radial_dual_density_integrable {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    (J : PhysicalDualCurrentAdmissible (generalRadialNaturalCurrent S eps)):
    IntegrableOn (radialPhysicalDualDensity eps F) (Ioo (0:ℝ) 1) volume := by
  have I:Integrable (fun x=>radialPhysicalDualDensity eps F x.1) diskMeasure:=
    (actual_weak_area_dual_density_integrable _ J).congr (actual_radial_dual_density_ae S eps)
  exact (Integrable.comp_fst_iff actual_full_circle_measure_nonzero).mp I

theorem actual_radial_dual_cost_integral {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    (J : PhysicalDualCurrentAdmissible (generalRadialNaturalCurrent S eps)):
    actualWeakAreaDualCost (generalRadialNaturalCurrent S eps)=
      2*π*(∫t in Ioo (0:ℝ) 1,radialPhysicalDualDensity eps F t) := by
  have I:Integrable (fun x=>radialPhysicalDualDensity eps F x.1) diskMeasure:=
    (actual_weak_area_dual_density_integrable _ J).congr (actual_radial_dual_density_ae S eps)
  unfold actualWeakAreaDualCost
  rw [integral_congr_ae (actual_radial_dual_density_ae S eps)]
  unfold diskMeasure at I ⊢
  rw [integral_prod _ I,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (∫φ in Ioc (0:ℝ) (2*π),radialPhysicalDualDensity eps F t)=2*π*radialPhysicalDualDensity eps F t
  rw [integral_const,smul_eq_mul]
  exact congrArg (fun z:ℝ=>z*radialPhysicalDualDensity eps F t) full_circle_real_mass

theorem actual_radial_original_entropy_infimum_integral {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps)
    (G : radialStatePeakSaturation eps F≤1):
    sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (generalRadialDiskForce S)) u eps))=
      -(2*π/eps)*(∫t in Ioo (0:ℝ) 1,radialPhysicalDualDensity eps F t) := by
  obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
  have K:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans (Z ▸ G))
  have J:=general_radial_current_certificate H P S eps K
  rw [actual_general_radial_nonsupercritical_entropy_infimum H P S E K,
    actual_radial_dual_cost_integral S eps J.1]
  ring

#print axioms actual_radial_original_entropy_infimum_integral
end AdS4CFT3.DiskQES.Angular
