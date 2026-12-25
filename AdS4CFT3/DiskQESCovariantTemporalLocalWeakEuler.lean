import AdS4CFT3.DiskQESCovariantTemporalLocalGapAdmissibility

/-! # Actual local weak temporal Euler equation

For an actual bounded-scaled periodic weak test near any
positive-gap portion of the actual optimum, the previous
uniform small scaling gives a genuine pair of feasible
variations. Its exact momentum pairing is homogeneous in
the test and the affine state height operator, so the scale
cancels. The resulting local weak equation is in the full
physical weighted chart; it does not presume the optimizer
admits a globally smooth temporal graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem weak_temporal_momentum_pair_scale (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert) (s : ℝ):
    weakTemporalMomentumPair h u (s • z)=ᵐ[diskMeasure] fun x=>s*weakTemporalMomentumPair h u z x := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_scale s z
  filter_upwards [R,A] with x X Y
  unfold weakTemporalMomentumPair
  rw [X,Y]
  unfold temporalBilinear minor
  ring

theorem actual_fixed_spatial_temporal_local_weak_euler {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u z : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w)
    {m δ : ℝ} (m0 : 0≤m) (δ0 : 0<δ) (Z : weakTemporalBoundedScaledTest z.1 m)
    (G : weakTemporalTestLocalizedGap h u.1 z.1 δ):
    Integrable (weakTemporalMomentumPair h u.1 z.1) diskMeasure ∧
      (∫x,weakTemporalMomentumPair h u.1 z.1 x ∂diskMeasure)=eps*inner ℝ F (periodicHeightOperator S.shape P z) := by
  have I:=actual_fixed_spatial_temporal_bounded_test_pair_integrable S P F eps u U M z.1 m0 Z
  obtain ⟨s,s0,H⟩:=actual_weak_temporal_local_test_scaled_admissible S U m0 δ0 Z G
  have A:=actual_fixed_spatial_temporal_small_gap_stationarity S P F eps u (s • z) U H M
  have E:=weak_temporal_momentum_pair_scale h u.1 z.1 s
  have Q:=A.2
  change (∫x,weakTemporalMomentumPair h u.1 (s • z.1) x ∂diskMeasure)=_ at Q
  rw [integral_congr_ae E,integral_const_mul,map_smul,real_inner_smul_right] at Q
  refine ⟨I,?_⟩
  apply mul_left_cancel₀ s0.ne'
  linarith only [Q]

#print axioms actual_fixed_spatial_temporal_local_weak_euler
end AdS4CFT3.DiskQES.Covariant
