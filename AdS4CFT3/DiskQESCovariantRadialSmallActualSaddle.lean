import AdS4CFT3.DiskQESCovariantRadialSmallPhysicalCutMinimum
import AdS4CFT3.DiskQESCovariantZeroPhysicalSpatialTest
import AdS4CFT3.DiskQESCovariantRadialSmallWeakTimeMaximum

/-! # Actual small independent radial-source two-normal physical saddle

The constructive small-source solution has both actual finite
physical normal graphs. Its spatial normal is a local minimum
on every compact C² periodic physical spatial line at
sufficiently small moving physical-z cutoff (zero-energy tests
are invariant), while its temporal normal is the achieved
global maximum in the full completed periodic physical
spacelike weak domain at fixed spatial shape. This is a real
coupled source-dependent saddle in the covariant disk
formalization's stated sense, not global maximin or general
HRT/QFT state existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.actual_weak_spatial_local_minimum {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ActualCovariantLocalSpatialMinimum S.spatialGraph (diskEnergyVector S.finite_graphs.2.1)
      (radialChart (radialClosedHeightExtension Fs)) 1 := by
  intro ψ C P a b A B AB Z
  let G:=compact_chart_trial_physical C P A B Z
  have N:0≤graphQuadValue (compactChartGraph ψ):=by
    unfold graphQuadValue
    apply integral_nonneg_of_ae
    filter_upwards [ae_actual_depth] with x X
    exact quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  by_cases Q:graphQuadValue (compactChartGraph ψ)=0
  · obtain ⟨ZH,_,_⟩:=physical_zero_quad_graph_ae_zero G Q
    have E:(∫x,1*radialChart (radialClosedHeightExtension Fs) x*ψ x ∂diskMeasure)=0:=by
      have Z0:(fun x:ℝ×ℝ=>1*radialChart (radialClosedHeightExtension Fs) x*ψ x)=ᵐ[diskMeasure] 0:=by
        filter_upwards [ZH] with x X
        change ψ x=0 at X
        rw [X,mul_zero]
        rfl
      rw [integral_congr_ae Z0];simp
    refine ⟨1,zero_lt_one,?_⟩
    intro p T
    apply Eventually.of_forall
    intro s
    change weakTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ 0)
      (diskEnergyVector S.finite_graphs.2.1)+0*(∫x,1*radialChart (radialClosedHeightExtension Fs) x*ψ x ∂diskMeasure)≤
      weakTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ s)
      (diskEnergyVector S.finite_graphs.2.1)+s*(∫x,1*radialChart (radialClosedHeightExtension Fs) x*ψ x ∂diskMeasure)
    rw [covariant_zero_physical_spatial_test_cut_eq S.finite_graphs.1 C G Q _ p 0,
      covariant_zero_physical_spatial_test_cut_eq S.finite_graphs.1 C G Q _ p s,E]
    simp
  · obtain ⟨p0,p0pos,L⟩:=S.actual_physical_cut_spatial_local_min C P A B Z (lt_of_le_of_ne N (Ne.symm Q))
    refine ⟨p0,p0pos,?_⟩
    intro p W
    have E:=L p W
    simp only [one_mul,radialChart]
    simpa only [←actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1] using E

theorem exists_actual_small_covariant_radial_saddle (Fs Ft : RadialClosedHeight)
    (F : ‖Fs‖≤1/32) (T : ‖Ft‖≤1/16):
    ∃ (S : SmallActualCovariantRadialSolution Fs Ft) (lo hi : ℝ)
      (Bnd : FixedSpatialTemporalBounds S.spatialGraph (1/64) lo hi),
      let P:=S.finite_graphs.2.2.1
      let u:periodicPhysicalClosure Bnd.shape P:=
        ⟨diskEnergyVector S.finite_graphs.2.1,periodic_gradient_mem Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
      u∈periodicTemporalDomain Bnd.shape P ∧
      ActualCovariantLocalSpatialMinimum S.spatialGraph u.1 (radialChart (radialClosedHeightExtension Fs)) 1 ∧
      ∀v∈periodicTemporalDomain Bnd.shape P,
        actualWeakTemporalNegativeScore Bnd.shape P (-radialAffineDiskForce S.temporal_source_affine) 1 u≤
        actualWeakTemporalNegativeScore Bnd.shape P (-radialAffineDiskForce S.temporal_source_affine) 1 v := by
  obtain ⟨S⟩:=exists_small_actual_covariant_radial_solution Fs Ft F T
  obtain ⟨lo,hi,Bnd,U,M⟩:=S.complete_weak_temporal_maximum
  exact ⟨S,lo,hi,Bnd,U,S.actual_weak_spatial_local_minimum,M⟩

#print axioms exists_actual_small_covariant_radial_saddle
end AdS4CFT3.DiskQES.Covariant
