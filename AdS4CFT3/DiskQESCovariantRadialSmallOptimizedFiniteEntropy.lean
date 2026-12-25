import AdS4CFT3.DiskQESCovariantRadialSmallFiniteSpatialLine

/-! # Actual local minimum of the temporally optimized finite entropy

The constructed radial saddle has the achieved full weak
temporal maximum at the base shape. For any small compact
periodic physical spatial-line variation, the old actual time
graph remains feasible in its own complete weak domain. That
new domain has a unique actual temporal maximum by the
previous nonlinear measured-domain theorem. Its optimized
renormalized covariant entropy is therefore at least the base
value, because the fixed old temporal graph already gives
the true physical finite-part spatial local comparison.

This is a local *min of max* envelope over the explicit
physical spatial-line class and complete temporal domain.
It must not be conflated with unrestricted global maximin,
global spatial minimum, or general HRT/QFT state existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.base_optimized_finite_entropy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ∃ (lo hi:ℝ) (Bnd:FixedSpatialTemporalBounds S.spatialGraph (1/64) lo hi),
      let P:=S.finite_graphs.2.2.1
      let u:periodicPhysicalClosure Bnd.shape P:=
        ⟨diskEnergyVector S.finite_graphs.2.1,periodic_gradient_mem Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
      u∈periodicTemporalDomain Bnd.shape P ∧
      actualWeakCovariantFinitePart Bnd.shape P (radialChart (radialClosedHeightExtension Fs))
        (-radialAffineDiskForce S.temporal_source_affine) u=S.fixedTimeFiniteScore S.spatialGraph ∧
      ∀v∈periodicTemporalDomain Bnd.shape P,
        actualWeakCovariantFinitePart Bnd.shape P (radialChart (radialClosedHeightExtension Fs))
          (-radialAffineDiskForce S.temporal_source_affine) v≤S.fixedTimeFiniteScore S.spatialGraph := by
  obtain ⟨lo,hi,Bnd,U,M⟩:=S.complete_weak_temporal_maximum
  let P:=S.finite_graphs.2.2.1
  let u:periodicPhysicalClosure Bnd.shape P:=⟨diskEnergyVector S.finite_graphs.2.1,
    periodic_gradient_mem Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
  let Fs0:=radialChart (radialClosedHeightExtension Fs)
  let Ft0:= -radialAffineDiskForce S.temporal_source_affine
  have E:actualWeakCovariantFinitePart Bnd.shape P Fs0 Ft0 u=S.fixedTimeFiniteScore S.spatialGraph:=
    actual_physical_covariant_finite_part_rep Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2 Fs0 Ft0
  refine ⟨lo,hi,Bnd,U,E,?_⟩
  intro v V
  rw [←E]
  have Q:=M v V
  unfold actualWeakCovariantFinitePart
  linarith only [Q]

theorem SmallActualCovariantRadialSolution.optimized_local_spatial_finite_entropy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (Pψ : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∀ᶠs in 𝓝 (0:ℝ),
      let h1:=physicalCovariantSpatialLine S.spatialGraph ψ s
      ∃ (B1 lo hi:ℝ) (Bnd:FixedSpatialTemporalBounds h1 B1 lo hi),
        let P1:=actual_covariant_spatial_line_periodic S.finite_graphs.2.2.1 Pψ s
        ∃! v:periodicPhysicalClosure Bnd.shape P1,
          v∈periodicTemporalDomain Bnd.shape P1 ∧
          (∀w∈periodicTemporalDomain Bnd.shape P1,
            actualWeakTemporalNegativeScore Bnd.shape P1 (-radialAffineDiskForce S.temporal_source_affine) 1 v≤
              actualWeakTemporalNegativeScore Bnd.shape P1 (-radialAffineDiskForce S.temporal_source_affine) 1 w) ∧
          S.fixedTimeFiniteScore S.spatialGraph≤
            actualWeakCovariantFinitePart Bnd.shape P1 (radialChart (radialClosedHeightExtension Fs))
              (-radialAffineDiskForce S.temporal_source_affine) v := by
  have E:=S.fixed_time_finite_spatial_line_min C Pψ A B Z
  have V:=S.same_time_nearby_spatial_weak_feasible C A B Z
  filter_upwards [E,V] with s E0 V0
  obtain ⟨B1,lo,hi,Bnd⟩:=actual_compact_spatial_line_fixed_temporal_bounds S.finite_graphs.1
    (by norm_num) S.spatial_scaled_slope C Pψ A B Z s
  let P1:=actual_covariant_spatial_line_periodic S.finite_graphs.2.2.1 Pψ s
  let Fs0:=radialChart (radialClosedHeightExtension Fs)
  let Ft0:= -radialAffineDiskForce S.temporal_source_affine
  obtain ⟨v,⟨V1,M⟩,U⟩:=actual_fixed_spatial_weak_temporal_maximum_exists_unique Bnd P1 Ft0 1
  let w:periodicPhysicalClosure Bnd.shape P1:=⟨diskEnergyVector S.finite_graphs.2.1,
    periodic_gradient_mem Bnd.shape P1 S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
  have W:w∈periodicTemporalDomain Bnd.shape P1:=
    actual_temporal_physical_graph_as_weak_feasible Bnd.shape P1 S.finite_graphs.2.1 S.finite_graphs.2.2.2 V0
  have E1:actualWeakCovariantFinitePart Bnd.shape P1 Fs0 Ft0 w=
    S.fixedTimeFiniteScore (physicalCovariantSpatialLine S.spatialGraph ψ s):=
    actual_physical_covariant_finite_part_rep Bnd.shape P1 S.finite_graphs.2.1 S.finite_graphs.2.2.2 Fs0 Ft0
  have E2:actualWeakCovariantFinitePart Bnd.shape P1 Fs0 Ft0 w≤
      actualWeakCovariantFinitePart Bnd.shape P1 Fs0 Ft0 v:=by
    have Q:=M w W
    unfold actualWeakCovariantFinitePart
    linarith only [Q]
  refine ⟨B1,lo,hi,Bnd,v,⟨V1,M,E0.trans (E1.symm.le.trans E2)⟩,?_⟩
  intro y Y
  exact U y ⟨Y.1,Y.2.1⟩

#print axioms SmallActualCovariantRadialSolution.optimized_local_spatial_finite_entropy
end AdS4CFT3.DiskQES.Covariant
