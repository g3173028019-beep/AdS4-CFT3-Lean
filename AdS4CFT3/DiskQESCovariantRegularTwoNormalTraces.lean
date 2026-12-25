import AdS4CFT3.DiskQESCovariantRegularSpatialMomentum
import AdS4CFT3.DiskQESAngularRegularInverseScaledBound

/-! # Actual weighted-energy boundary traces for both normal jet pairs

The literal spatial graph and genuine weak temporal gradient
both have finite physical weighted energy. Their regular
periodic representatives therefore vanish at the UV rim,
and their angular components vanish at the axial endpoint.
These are not extra boundary conditions imposed on the
covariant equations: the actual weighted radial/angular
singularities force them from finite energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_regular_covariant_normal_traces {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    (∀φ,P (0,φ)=0) ∧ (∀φ,Q (0,φ)=0) ∧ (∀φ,R (0,φ)=0) ∧ (∀φ,A (0,φ)=0) ∧
    (∀φ,Q (1,φ)=0) ∧ (∀φ,A (1,φ)=0) := by
  obtain ⟨R0,A0⟩:=actual_weak_temporal_graph_derivatives H0
  have PRep:weakPhysicalUnweightedRadial (diskEnergyVector H0)=ᵐ[diskMeasure] P:=R0.trans M.spatialRadialRep
  have QRep:weakPhysicalUnweightedAngular (diskEnergyVector H0)=ᵐ[diskMeasure] Q:=A0.trans M.spatialAngularRep
  have RRep:weakPhysicalUnweightedRadial u=ᵐ[diskMeasure] R:=M.temporalRadialRep
  have ARep:weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A:=M.temporalAngularRep
  exact ⟨actual_regular_inverse_radial_rim_zero M.spatialRadialSmooth.continuous M.spatialRadialPeriodic PRep,
    actual_regular_inverse_angular_rim_zero M.spatialAngularSmooth.continuous M.spatialAngularPeriodic QRep,
    actual_regular_inverse_radial_rim_zero M.temporalRadialSmooth.continuous M.temporalRadialPeriodic RRep,
    actual_regular_inverse_angular_rim_zero M.temporalAngularSmooth.continuous M.temporalAngularPeriodic ARep,
    actual_regular_inverse_angular_axis_zero M.spatialAngularSmooth.continuous M.spatialAngularPeriodic QRep,
    actual_regular_inverse_angular_axis_zero M.temporalAngularSmooth.continuous M.temporalAngularPeriodic ARep⟩

theorem actual_regular_covariant_height_force_eq_scale_work {h : ℝ→ℝ→ℝ}
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    weakTemporalScaleWorkDensity h u=ᵐ[diskMeasure] regularSpatialHeightForce H P Q R A := by
  filter_upwards [M.heightRep,M.spatialRadialRep,M.spatialAngularRep,M.temporalRadialRep,M.temporalAngularRep,
    regular_temporal_chart_determinant_rep M] with x H0 P0 Q0 R0 A0 D0
  unfold weakTemporalScaleWorkDensity regularSpatialHeightForce explicitSpatialHeightForce
  rw [H0,P0,Q0,R0,A0,D0]
  unfold regularTemporalDeterminant
  ring

theorem actual_regular_covariant_height_force_integrable_bound {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (O : ∀v∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 F eps u≤actualWeakTemporalNegativeScore S.shape P0 F eps v)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A):
    Integrable (regularSpatialHeightForce H P Q R A) diskMeasure ∧
      (∫x,regularSpatialHeightForce H P Q R A x ∂diskMeasure)≤eps*inner ℝ F (periodicHeightOperator S.shape P0 u) := by
  obtain ⟨I,W⟩:=actual_fixed_spatial_temporal_maximum_scale_work_bound S P0 F eps u U O
  have E:=actual_regular_covariant_height_force_eq_scale_work M
  exact ⟨I.congr E,(integral_congr_ae E).symm.le.trans W⟩

#print axioms actual_regular_covariant_normal_traces
#print axioms actual_regular_covariant_height_force_integrable_bound
end AdS4CFT3.DiskQES.Covariant
