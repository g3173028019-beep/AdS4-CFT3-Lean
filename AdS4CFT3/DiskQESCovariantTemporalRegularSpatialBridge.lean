import AdS4CFT3.DiskQESCovariantTemporalMaximumScaleWork
import AdS4CFT3.DiskQESAngularRegularOptimumActualCubicGraph

/-! # Actual regular spatial QES graph meets the nonlinear temporal variational bounds

The original physical cubic-rim graph reconstructed from the
regular static inverse has actual bounded redshift and bounded
scaled Gram from its necessary zero axial angular trace
and regular inverse representatives. Thus it qualifies as the
fixed spatial graph for the exact complete temporal loss
variational theorem. For every independent affine temporal
state force, the unique strictly-spacelike-a.e. time-normal
maximizer exists in that physical periodic completion.
This holds the spatial graph fixed and does not assert that
the resulting time-normal solution remains spatially extremal.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_regular_spatial_graph_temporal_bounds {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃B lo hi,FixedSpatialTemporalBounds (anchoredRegularPhysicalPrimitive R) B lo hi := by
  let H:=actual_regular_inverse_primitive_physical_graph S CR Z
  obtain ⟨B,M,W⟩:=actual_regular_inverse_scaled_square_uniform_bound S.radialSmooth.continuous
    S.angularSmooth S.radialPeriodic S.angularPeriodic S.radialRep S.angularRep
  obtain ⟨E,F⟩:=actual_regular_inverse_primitive_graph_derivatives S
  have C:spatialGraphScaledSlopeBound (anchoredRegularPhysicalPrimitive R) B:=by
    unfold spatialGraphScaledSlopeBound
    filter_upwards [W,E,F,S.radialRep,S.angularRep,ae_actual_depth] with x V X Y U A0 T
    have P:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have Q:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    have U0:(u 0 x)^2=radialWeight x.1*(R x)^2:=by
      rw [←U];unfold weakPhysicalUnweightedRadial
      rw [div_pow,sq_sqrt P.le];field_simp [P.ne']
    have A1:(u 1 x)^2=angularWeight x.1*(A x)^2:=by
      rw [←A0];unfold weakPhysicalUnweightedAngular
      rw [div_pow,sq_sqrt Q.le];field_simp [Q.ne']
    rw [X,Y]
    rw [U0,A1] at V
    have E:K x.1 (R x) (A x)=x.1^2*(radialWeight x.1*(R x)^2+angularWeight x.1*(A x)^2):=by
      unfold K radialWeight angularWeight
      field_simp [T.1.ne',(ang_pos T).ne'] <;> ring
    rw [E]
    exact V
  obtain ⟨lo,hi,D⟩:=actual_fixed_spatial_temporal_bounds H M C
  exact ⟨B,lo,hi,D⟩

theorem actual_regular_spatial_fixed_temporal_maximum {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (F : DiskGradientL2) (eps : ℝ):
    let H:=actual_regular_inverse_primitive_physical_graph S CR Z
    let P:=anchored_regular_primitive_periodic S.radialPeriodic
    ∃!v:periodicPhysicalClosure H P,v∈periodicTemporalDomain H P ∧
      (∀w∈periodicTemporalDomain H P,actualWeakTemporalNegativeScore H P F eps v≤
        actualWeakTemporalNegativeScore H P F eps w) ∧
      (∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant (anchoredRegularPhysicalPrimitive R) v.1 x) := by
  dsimp only
  obtain ⟨B,lo,hi,D⟩:=actual_regular_spatial_graph_temporal_bounds S CR Z
  let P:=anchored_regular_primitive_periodic S.radialPeriodic
  obtain ⟨v,⟨V,M⟩,U⟩:=actual_fixed_spatial_weak_temporal_maximum_exists_unique D P F eps
  refine ⟨v,⟨V,M,actual_fixed_spatial_temporal_maximum_positive_gap D P F eps v V M⟩,?_⟩
  intro w W
  exact U w ⟨W.1,W.2.1⟩

#print axioms actual_regular_spatial_fixed_temporal_maximum
end AdS4CFT3.DiskQES.Covariant
