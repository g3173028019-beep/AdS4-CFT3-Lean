import AdS4CFT3.DiskQESCovariantTemporalMaximumStability

/-! # The exact unforced temporal optimum is the static slice

At fixed physical spatial graph and absent affine time-state
work the original nonlinear covariant area is maximized by the
zero temporal normal. Strict physical loss coercivity rules out
any different complete periodic weak gradient. Thus the known
time-reflection-symmetric slice is recovered globally in this
temporal sector, not just by a quadratic perturbation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_weak_temporal_loss_zero (h : ℝ→ℝ→ℝ):
    actualWeakTemporalLoss h 0=0 := by
  have E:weakTemporalLossDensity h 0=ᵐ[diskMeasure] 0:=by
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x E0
    have X:(0:DiskGradientL2) x=0:=E0
    unfold weakTemporalLossDensity weakUnweightedR weakUnweightedA
    change temporalPhysicalLoss x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
      ((0:DiskGradientL2) x/sqrt (radialWeight x.1)) ((0:DiskGradientL2) x/sqrt (angularWeight x.1))=0
    rw [X,zero_div,zero_div]
    unfold temporalPhysicalLoss
    rw [static_limit]
    change (sqrt (spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x))-
      sqrt (spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x)))/x.1^2=0
    rw [sub_self,zero_div]
  unfold actualWeakTemporalLoss
  rw [integral_congr_ae E]
  change (∫_ : ℝ×ℝ,(0:ℝ) ∂diskMeasure)=0
  exact integral_zero _ _

theorem actual_unforced_fixed_spatial_temporal_maximum_is_zero {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀v∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F 0 u≤actualWeakTemporalNegativeScore S.shape P F 0 v):
    u=0 := by
  have Z:(0:periodicPhysicalClosure S.shape P)∈periodicTemporalDomain S.shape P:=weak_temporal_zero_feasible h
  have E:=actual_temporal_optimal_score_gap S P F 0 U Z M
  unfold actualWeakTemporalNegativeScore at E
  simp only [zero_mul,sub_zero] at E
  change lo/(4*sqrt (1+B))*‖u‖^2≤actualWeakTemporalLoss h (0:DiskEnergyHilbert)-actualWeakTemporalLoss h u.1 at E
  rw [actual_weak_temporal_loss_zero,zero_sub] at E
  have A:=actual_weak_temporal_loss_coercive S U
  have B0:0<sqrt (1+B):=sqrt_pos.mpr (by linarith only [S.scaledNonneg])
  have C:0<lo/(4*sqrt (1+B)):=div_pos S.redshiftLowerPos (mul_pos (by norm_num) B0)
  have D:0≤actualWeakTemporalLoss h u.1:=(mul_nonneg
    (div_nonneg S.redshiftLowerPos.le (mul_nonneg (by norm_num) B0.le)) (sq_nonneg ‖u.1‖)).trans A
  have L:lo/(4*sqrt (1+B))*‖u‖^2≤0:=E.trans (neg_nonpos.mpr D)
  have N:‖u‖^2≤0:=nonpos_of_mul_nonpos_right L C
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm N (sq_nonneg _)))

#print axioms actual_unforced_fixed_spatial_temporal_maximum_is_zero
end AdS4CFT3.DiskQES.Covariant
