import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipSlopeCore
/-! Smooth compact source bounds and the first residual forcing. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open AdS4CFT3.Scalar.Thermal Jost
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

/-- Joint bounds for the actual load, its first two derivatives,
and the compact solution. Only continuous functions on Icc are
used; no unproved control of the singular derivatives enters. -/
lemma ext_source_bounds {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃B:ℝ,0≤B ∧ ∀x∈Icc (0:ℝ) 1,
      ‖Y x‖≤B ∧ ‖loadP 3 K c x‖≤B ∧ ‖extVD K c x‖≤B ∧ ‖extVDD K c x‖≤B:=by
  have L:=ext_load_continuous K0 rt
  have D:ContinuousOn (extVD K c) (Icc 0 1):=fun x X=>
    (ext_VDD K0 rt X).continuousAt.continuousWithinAt
  have DD:ContinuousOn (extVDD K c) (Icc 0 1):=by
    intro x X
    exact ((((ext_load_smooth K0 rt X).derivWithin (m:=2) (by norm_num)).derivWithin
      (m:=1) (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨B0,H0⟩:=isCompact_Icc.bddAbove_image (A.continuous.continuousOn (s:=Icc (0:ℝ) 1)).norm
  obtain ⟨B1,H1⟩:=isCompact_Icc.bddAbove_image L.norm
  obtain ⟨B2,H2⟩:=isCompact_Icc.bddAbove_image D.norm
  obtain ⟨B3,H3⟩:=isCompact_Icc.bddAbove_image DD.norm
  have b0:0≤B0:=(norm_nonneg (Y 0)).trans (H0 ⟨0,by norm_num,rfl⟩)
  refine ⟨max B0 (max B1 (max B2 B3)),b0.trans (le_max_left _ _),?_⟩
  intro x X
  have hy:‖Y x‖≤B0:=H0 ⟨x,X,rfl⟩
  exact ⟨hy.trans (le_max_left _ _),
    (H1 ⟨x,X,rfl⟩).trans (le_max_of_le_right (le_max_left _ _)),
    (H2 ⟨x,X,rfl⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (H3 ⟨x,X,rfl⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
