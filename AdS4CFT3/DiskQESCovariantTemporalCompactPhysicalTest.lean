import AdS4CFT3.DiskQESCovariantTemporalLocalWeakEuler
import AdS4CFT3.DiskQESAngularCompactChartTrial
import AdS4CFT3.DiskQESAngularNoncompactAngularDualCertificate

/-! # Literal compact periodic graph tests in the temporal Euler equation

This identifies actual physical graph derivatives in the
completed temporal test space and proves they have bounded
scaled size when the chart test is C² and supported strictly
inside a radial collar. A local causal lower bound on that
collar is sufficient for the physical weak Euler equation
with the literal chart derivatives and prescribed continuous
state source. No arbitrary Hilbert test is assumed to be a
classical graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_weak_temporal_graph_derivatives {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    weakUnweightedR (diskEnergyVector G)=ᵐ[diskMeasure] measuredGraphR g ∧
    weakUnweightedA (diskEnergyVector G)=ᵐ[diskMeasure] measuredGraphA g := by
  constructor
  · have E:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
    filter_upwards [E,ae_actual_depth] with x X T
    have R:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    unfold weakUnweightedR
    rw [X]
    unfold physicalWeightedR
    field_simp [(sqrt_pos.mpr R).ne']
  · have E:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
    filter_upwards [E,ae_actual_depth] with x X T
    have A:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    unfold weakUnweightedA
    rw [X]
    unfold physicalWeightedA
    field_simp [(sqrt_pos.mpr A).ne']

theorem actual_temporal_compact_chart_test_bound {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    let G:=compact_chart_trial_physical C P A B Z
    ∃m≥0,weakTemporalBoundedScaledTest (diskEnergyVector G) m := by
  dsimp only
  let G:=compact_chart_trial_physical C P A B Z
  let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
  let f:=fun x:ℝ×ℝ=>K x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x)/x.1^2
  have ⟨R,A0⟩:=compact_chart_partials_differentiable C
  have F:ContinuousOn f S:=by
    have T:∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
    have W:ContinuousOn (fun x:ℝ×ℝ=>ang x.1) S:=by unfold ang;fun_prop
    have K1:ContinuousOn (fun x:ℝ×ℝ=>K x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x)) S:=by
      unfold K
      exact (W.mul (R.continuous.continuousOn.pow 2)).add ((A0.continuous.continuousOn.pow 2).div W (fun x X=>(ang_pos (T x X)).ne'))
    exact K1.div (continuous_fst.continuousOn.pow 2) (fun x X=>(sq_pos_of_pos (T x X).1).ne')
  obtain ⟨M,MB⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_bound_of_continuousOn F
  let m:=sqrt (max 0 M)
  refine ⟨m,sqrt_nonneg _,?_⟩
  obtain ⟨R0,A1⟩:=actual_weak_temporal_graph_derivatives G
  unfold weakTemporalBoundedScaledTest
  filter_upwards [R0,A1,ae_actual_depth,ae_actual_angular_chart] with x X Y T Q
  rw [X,Y]
  by_cases H:x.1∈Icc a b
  · have L:f x≤max 0 M:=by
      have J:|f x|≤M:=by simpa only [Real.norm_eq_abs] using MB x ⟨H,Ioc_subset_Icc_self Q⟩
      exact (le_abs_self _).trans (J.trans (le_max_right _ _))
    have E: f x≤m^2:=by rw [show m^2=max 0 M from sq_sqrt (le_max_left _ _)];exact L
    unfold f at E
    have R0:= (div_le_iff₀ (sq_pos_of_pos T.1)).mp E
    unfold measuredGraphR measuredGraphA
    rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
    exact R0
  · obtain ⟨R1,A2⟩:=compact_chart_derivatives_outside Z (φ:=x.2) H
    unfold measuredGraphR measuredGraphA K
    rw [R1,A2]
    simp only [zero_pow (by norm_num : 2≠0),mul_zero,zero_div,add_zero]
    positivity

theorem actual_temporal_compact_chart_test_localized {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a b δ : ℝ} (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (D : ∀ᵐx ∂diskMeasure,x.1∈Icc a b→δ≤weakTemporalDeterminant h u x):
    let G:=compact_chart_trial_physical C P A B Z
    weakTemporalTestLocalizedGap h u (diskEnergyVector G) δ := by
  dsimp only
  let G:=compact_chart_trial_physical C P A B Z
  obtain ⟨R0,A0⟩:=actual_weak_temporal_graph_derivatives G
  unfold weakTemporalTestLocalizedGap
  filter_upwards [D,R0,A0] with x X R A0
  by_cases H:x.1∈Icc a b
  · exact Or.inl (X H)
  · obtain ⟨J,L⟩:=compact_chart_derivatives_outside Z (φ:=x.2) H
    exact Or.inr ⟨R.trans J,A0.trans L⟩

def weakTemporalPhysicalMomentumR (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  redshift (measuredGraphHeight h x)*temporalMatrixRadial x.1 (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)/(x.1^2*sqrt (weakTemporalDeterminant h u x))

def weakTemporalPhysicalMomentumA (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  redshift (measuredGraphHeight h x)*temporalMatrixAngular x.1 (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)/(x.1^2*sqrt (weakTemporalDeterminant h u x))

theorem weak_temporal_momentum_pair_physical_graph {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert):
    weakTemporalMomentumPair h u (diskEnergyVector G)=ᵐ[diskMeasure] fun x=>
      weakTemporalPhysicalMomentumR h u x*measuredGraphR g x+weakTemporalPhysicalMomentumA h u x*measuredGraphA g x := by
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives G
  filter_upwards [R,A] with x X Y
  unfold weakTemporalMomentumPair weakTemporalPhysicalMomentumR weakTemporalPhysicalMomentumA
  rw [X,Y,temporal_bilinear_matrix_pair]
  ring

theorem actual_fixed_spatial_temporal_compact_chart_weak_euler {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (CF : Continuous F) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P (actualPrescribedContinuousStateForce CF) eps u≤
        actualWeakTemporalNegativeScore S.shape P (actualPrescribedContinuousStateForce CF) eps w)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    {a b δ : ℝ} (A : 0<a) (B0 : b<1) (δ0 : 0<δ)
    (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (D : ∀ᵐx ∂diskMeasure,x.1∈Icc a b→δ≤weakTemporalDeterminant h u.1 x):
    Integrable (fun x=>weakTemporalPhysicalMomentumR h u.1 x*compactChartPartialR ψ x+
      weakTemporalPhysicalMomentumA h u.1 x*compactChartPartialA ψ x) diskMeasure ∧
    (∫x,weakTemporalPhysicalMomentumR h u.1 x*compactChartPartialR ψ x+
      weakTemporalPhysicalMomentumA h u.1 x*compactChartPartialA ψ x ∂diskMeasure)=
      ∫x,eps*F x*ψ x ∂diskMeasure := by
  let G:=compact_chart_trial_physical C Q A B0 Z
  let z:periodicPhysicalClosure S.shape P:=⟨diskEnergyVector G,periodic_gradient_mem S.shape P G Q⟩
  obtain ⟨m,m0,K⟩:=actual_temporal_compact_chart_test_bound C Q A B0 Z
  have L:=actual_temporal_compact_chart_test_localized C Q A B0 Z D
  obtain ⟨I,W⟩:=actual_fixed_spatial_temporal_local_weak_euler S P (actualPrescribedContinuousStateForce CF) eps u z U M m0 δ0 K L
  have E:=weak_temporal_momentum_pair_physical_graph G h u.1
  have E0:weakTemporalMomentumPair h u.1 z.1=ᵐ[diskMeasure] (fun x=>
    weakTemporalPhysicalMomentumR h u.1 x*compactChartPartialR ψ x+
      weakTemporalPhysicalMomentumA h u.1 x*compactChartPartialA ψ x):=by
    filter_upwards [E] with x X
    change weakTemporalMomentumPair h u.1 (diskEnergyVector G) x=_
    rw [X]
    unfold measuredGraphR measuredGraphA
    rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
  refine ⟨I.congr E0,?_⟩
  rw [integral_congr_ae E0,show periodicHeightOperator S.shape P z=diskPhysicalHeightL2 G from
    periodic_height_operator_actual S.shape P G Q,actual_noncompact_angular_source_test_pair CF eps G] at W
  exact W

#print axioms actual_fixed_spatial_temporal_compact_chart_weak_euler
end AdS4CFT3.DiskQES.Covariant
