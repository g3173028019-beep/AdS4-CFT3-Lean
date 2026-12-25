import AdS4CFT3.DiskQESCovariantTemporalOptimalVariationalInequality

/-! # Exact variational characterization of the fixed-spatial temporal optimum

The genuine one-sided momentum inequality over the complete
causal weak class is necessary and sufficient for actual
global maximal generalized relative area plus affine state
work. For the reverse implication, the actual pointwise support
inequality follows by taking the endpoint-bounded segment
quotient limit, then integrating its genuine signed momentum.
No Euler equality is attributed to directions that violate
the causal constraint. Uniqueness is inherited from strict
physical area concavity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem temporal_directional_momentum_support {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0<determinant t h p q a b) (B : 0≤determinant t h p q c d):
    temporalDirectionalMomentum t h p q a b c d≤temporalPhysicalLoss t h p q c d-temporalPhysicalLoss t h p q a b := by
  apply le_of_tendsto (temporal_direction_loss_quotient_limit T h p q a b c d A B)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s X
  exact temporal_direction_loss_quotient_upper T h p q a b c d A.le B X.1 X.2.le

theorem actual_fixed_spatial_temporal_momentum_support {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h)
    (D : ∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant h u x)
    (I : Integrable (weakTemporalDirectionalMomentum h u v) diskMeasure):
    (∫x,weakTemporalDirectionalMomentum h u v x ∂diskMeasure)≤actualWeakTemporalLoss h v-actualWeakTemporalLoss h u := by
  have V0:∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x:=V
  have H:∀ᵐx ∂diskMeasure,weakTemporalDirectionalMomentum h u v x≤weakTemporalLossDensity h v x-weakTemporalLossDensity h u x:=by
    filter_upwards [D,V0,ae_actual_depth] with x A B0 T
    exact temporal_directional_momentum_support T _ _ _ _ _ _ _ A B0
  have I0:=actual_weak_temporal_loss_integrable S U
  have I1:=actual_weak_temporal_loss_integrable S V
  have L:=integral_mono_ae I (I1.sub I0) H
  change (∫x,weakTemporalDirectionalMomentum h u v x ∂diskMeasure)≤
    ∫x,weakTemporalLossDensity h v x-weakTemporalLossDensity h u x ∂diskMeasure at L
  rw [integral_sub I1 I0] at L
  exact L

theorem actual_fixed_spatial_temporal_maximum_iff_feasible_momentum {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P):
    (∀v∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps v) ↔
    (∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant h u.1 x) ∧
    ∀v∈periodicTemporalDomain S.shape P,
      Integrable (weakTemporalDirectionalMomentum h u.1 v.1) diskMeasure ∧
      eps*inner ℝ F (periodicHeightOperator S.shape P (v-u))≤
      ∫x,weakTemporalDirectionalMomentum h u.1 v.1 x ∂diskMeasure := by
  constructor
  · intro M
    exact ⟨actual_fixed_spatial_temporal_maximum_positive_gap S P F eps u U M,
      fun v V=>actual_fixed_spatial_temporal_variational_inequality S P F eps u v U V M⟩
  · rintro ⟨D,M⟩ v V
    obtain ⟨I,W⟩:=M v V
    have E:=actual_fixed_spatial_temporal_momentum_support S U V D I
    have X:=W.trans E
    rw [map_sub,inner_sub_right] at X
    unfold actualWeakTemporalNegativeScore
    linarith only [X]

#print axioms actual_fixed_spatial_temporal_maximum_iff_feasible_momentum
end AdS4CFT3.DiskQES.Covariant
