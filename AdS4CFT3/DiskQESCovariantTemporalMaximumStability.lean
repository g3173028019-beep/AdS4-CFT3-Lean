import AdS4CFT3.DiskQESCovariantTemporalWeakMaximum

/-! # Nonlinear time-normal response stability for supplied affine state work

At fixed spatial graph the exact Lorentzian physical area
loss is strongly convex on its whole closed causal domain.
Consequently differences of actual optimal temporal gradients
are Lipschitz in the difference of effective L² state forces.
The constant is geometric and finite even if the solutions
only have positive determinant a.e. It controls actual weak
height as well as weighted gradient, not only optimized values.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic

theorem actual_temporal_optimal_score_gap {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) {u v : periodicPhysicalClosure S.shape P}
    (U : u∈periodicTemporalDomain S.shape P) (V : v∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w):
    lo/(4*sqrt (1+B))*‖u-v‖^2≤actualWeakTemporalNegativeScore S.shape P F eps v-
      actualWeakTemporalNegativeScore S.shape P F eps u := by
  have A:=actual_weak_temporal_negative_score_midpoint S P F eps U V
  have J:=M _ (periodic_temporal_domain_midpoint S.shape P U V)
  have E:lo/(4*sqrt (1+B))=2*(lo/(8*sqrt (1+B))):=by ring
  rw [E]
  linarith only [A,J]

theorem actual_fixed_spatial_temporal_maximum_response_stability {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (F G : DiskGradientL2) (eps : ℝ) {u v : periodicPhysicalClosure S.shape P}
    (U : u∈periodicTemporalDomain S.shape P) (V : v∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w)
    (N : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P G eps v≤actualWeakTemporalNegativeScore S.shape P G eps w):
    ‖u-v‖≤(2*sqrt (1+B)/lo)*|eps| *‖F-G‖ := by
  let c:=lo/(2*sqrt (1+B))
  have C:0<c:=div_pos S.redshiftLowerPos (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith only [S.scaledNonneg])))
  have X:=actual_temporal_optimal_score_gap S P F eps U V M
  have Y:=actual_temporal_optimal_score_gap S P G eps V U N
  rw [norm_sub_rev v u] at Y
  unfold actualWeakTemporalNegativeScore at X Y
  have W:c*‖u-v‖^2≤eps*inner ℝ (F-G) (periodicHeightOperator S.shape P (u-v)):=by
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
    have E:c=2*(lo/(4*sqrt (1+B))):=by unfold c;ring
    rw [E]
    linarith only [X,Y]
  have A:eps*inner ℝ (F-G) (periodicHeightOperator S.shape P (u-v))≤
      (|eps| * ‖F-G‖)*‖u-v‖:=by
    calc
      _≤|eps*inner ℝ (F-G) (periodicHeightOperator S.shape P (u-v))|:=le_abs_self _
      _≤_:=by
        rw [abs_mul,←Real.norm_eq_abs]
        have L:=norm_inner_le_norm (𝕜:=ℝ) (F-G) (periodicHeightOperator S.shape P (u-v))
        calc
          _≤|eps| * (‖F-G‖*‖periodicHeightOperator S.shape P (u-v)‖):=mul_le_mul_of_nonneg_left L (abs_nonneg _)
          _≤_:=by
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound S.shape P (u-v)) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have Z:0≤‖u-v‖:=norm_nonneg _
  have E:0≤(2*sqrt (1+B)/lo)*|eps| *‖F-G‖:=by
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) S.redshiftLowerPos.le) (abs_nonneg _)) (norm_nonneg _)
  rcases eq_or_lt_of_le Z with D|D
  · rw [←D];exact E
  · have K:c*‖u-v‖≤|eps| * ‖F-G‖:=by
      apply le_of_mul_le_mul_right _ D
      rw [mul_assoc c,←pow_two]
      exact W.trans A
    have H:‖u-v‖≤(|eps| * ‖F-G‖)/c:=(le_div_iff₀ C).mpr (by rw [mul_comm];exact K)
    convert H using 1
    unfold c
    have B0:0<sqrt (1+B):=sqrt_pos.mpr (by linarith only [S.scaledNonneg])
    field_simp [S.redshiftLowerPos.ne',B0.ne'] <;> ring

#print axioms actual_fixed_spatial_temporal_maximum_response_stability
end AdS4CFT3.DiskQES.Covariant
