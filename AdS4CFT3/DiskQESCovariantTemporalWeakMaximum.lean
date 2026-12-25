import AdS4CFT3.DiskQESCovariantWeakTemporalMidpointFatou
import AdS4CFT3.DiskQESCovariantTemporalClosedMidpointMinimum

/-! # Existence and uniqueness of the fixed-spatial weak temporal maximum

In the true complete periodic physical gradient space, hold a
bounded-scaled-slope spatial graph fixed. The temporal domain
is a nonempty closed midpoint-stable actual spacelike set.
The full relative temporal loss is coercive, genuinely
strongly midpoint-convex and lower-semicontinuous. Subtracting
the supplied affine quantum-state height work retains the
midpoint estimate; the actual physical height norm is a contraction.
The direct method therefore gives a unique global temporal
maximum for every independent L² affine state force, with no
quadratic regularization. The optimum is in the closed
spacelike weak class; strict determinant and classical
regularity require further theorems. This is not a joint
coupled spatial-temporal saddle existence assertion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic

def periodicTemporalDomain {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    Set (periodicPhysicalClosure H P):=
  {u|u.1∈weakTemporalSpacelikeDomain h}

def actualWeakTemporalNegativeScore {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (u : periodicPhysicalClosure H P):ℝ:=
  actualWeakTemporalLoss h u.1-eps*inner ℝ F (periodicHeightOperator H P u)

theorem periodic_temporal_domain_closed {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    IsClosed (periodicTemporalDomain H P):=
  (weak_temporal_spacelike_closed h).preimage continuous_subtype_val

theorem periodic_temporal_domain_nonempty {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    (periodicTemporalDomain H P).Nonempty :=
  ⟨0,weak_temporal_zero_feasible h⟩

theorem periodic_temporal_domain_midpoint {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {u v : periodicPhysicalClosure H P} (U : u∈periodicTemporalDomain H P) (V : v∈periodicTemporalDomain H P):
    (1/2:ℝ) • (u+v)∈periodicTemporalDomain H P:=
  weak_temporal_spacelike_midpoint U V

theorem actual_weak_temporal_negative_score_bddBelow {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ):
    BddBelow (actualWeakTemporalNegativeScore S.shape P F eps '' periodicTemporalDomain S.shape P) := by
  let c:=lo/(2*sqrt (1+B))
  let K:=|eps| * ‖F‖
  have C:0<c:=div_pos S.redshiftLowerPos (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith only [S.scaledNonneg])))
  refine ⟨-K^2/(4*c),?_⟩
  rintro _ ⟨u,U,rfl⟩
  have A:c*‖u‖^2≤actualWeakTemporalLoss h u.1:=actual_weak_temporal_loss_coercive S U
  have Z:eps*inner ℝ F (periodicHeightOperator S.shape P u)≤K*‖u‖:=by
    calc
      _≤|eps*inner ℝ F (periodicHeightOperator S.shape P u)|:=le_abs_self _
      _≤K*‖u‖:=by
        rw [abs_mul,←Real.norm_eq_abs]
        unfold K
        have B:=norm_inner_le_norm (𝕜:=ℝ) F (periodicHeightOperator S.shape P u)
        calc
          _≤|eps| *(‖F‖*‖periodicHeightOperator S.shape P u‖):=mul_le_mul_of_nonneg_left B (abs_nonneg _)
          _≤_:=by
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound S.shape P u) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have E0: -K^2/(4*c)≤c*‖u‖^2-K*‖u‖:=by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) C)).mpr
    nlinarith only [sq_nonneg (2*c*‖u‖-K)]
  unfold actualWeakTemporalNegativeScore
  linarith only [A,Z,E0]

theorem actual_weak_temporal_negative_score_midpoint {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ)
    {u v : periodicPhysicalClosure S.shape P} (U : u∈periodicTemporalDomain S.shape P) (V : v∈periodicTemporalDomain S.shape P):
    actualWeakTemporalNegativeScore S.shape P F eps ((1/2:ℝ) • (u+v))+
      lo/(8*sqrt (1+B))*‖u-v‖^2≤
      (actualWeakTemporalNegativeScore S.shape P F eps u+actualWeakTemporalNegativeScore S.shape P F eps v)/2 := by
  have M:=actual_weak_temporal_loss_midpoint S U V
  unfold actualWeakTemporalNegativeScore
  rw [map_smul,map_add,real_inner_smul_right,inner_add_right]
  change actualWeakTemporalLoss h ((1/2:ℝ) • (u.1+v.1))-eps*((1/2:ℝ)*
    (inner ℝ F (periodicHeightOperator S.shape P u)+inner ℝ F (periodicHeightOperator S.shape P v)))+
      lo/(8*sqrt (1+B))*‖u.1-v.1‖^2≤_
  linarith only [M]

theorem actual_weak_temporal_negative_score_lsc {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {u : ℕ→periodicPhysicalClosure S.shape P} {v : periodicPhysicalClosure S.shape P} {m : ℝ}
    (U : ∀n,u n∈periodicTemporalDomain S.shape P) (L : Tendsto u atTop (𝓝 v))
    (M : Tendsto (fun n=>actualWeakTemporalNegativeScore S.shape P F eps (u n)) atTop (𝓝 m)):
    actualWeakTemporalNegativeScore S.shape P F eps v≤m := by
  have T:Tendsto (fun n=>eps*inner ℝ F (periodicHeightOperator S.shape P (u n))) atTop
      (𝓝 (eps*inner ℝ F (periodicHeightOperator S.shape P v))):=
    (tendsto_const_nhds.inner (𝕜:=ℝ) ((periodicHeightOperator S.shape P).continuous.continuousAt.tendsto.comp L)).const_mul eps
  have A:Tendsto (fun n=>actualWeakTemporalLoss h (u n).1) atTop
      (𝓝 (m+eps*inner ℝ F (periodicHeightOperator S.shape P v))):=
    (M.add T).congr (fun n=>by unfold actualWeakTemporalNegativeScore;ring)
  have B0:Tendsto (fun n=>(u n).1) atTop (𝓝 v.1):=
    continuous_subtype_val.continuousAt.tendsto.comp L
  have C:=actual_weak_temporal_loss_fatou S U B0 A
  unfold actualWeakTemporalNegativeScore
  linarith only [C]

theorem actual_fixed_spatial_weak_temporal_maximum_exists_unique {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    ∃!u:periodicPhysicalClosure S.shape P,u∈periodicTemporalDomain S.shape P ∧
      ∀v∈periodicTemporalDomain S.shape P,
        actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps v := by
  have C:0<lo/(8*sqrt (1+B)):=div_pos S.redshiftLowerPos
    (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith only [S.scaledNonneg])))
  exact closed_midpoint_minimizer_exists_unique (periodic_temporal_domain_nonempty S.shape P)
    (periodic_temporal_domain_closed S.shape P) (fun u U v V=>periodic_temporal_domain_midpoint S.shape P U V)
    (actualWeakTemporalNegativeScore S.shape P F eps)
    (actual_weak_temporal_negative_score_bddBelow S P F eps) C
    (fun u U v V=>actual_weak_temporal_negative_score_midpoint S P F eps U V)
    (fun U L M=>actual_weak_temporal_negative_score_lsc S P F eps U L M)

#print axioms actual_fixed_spatial_weak_temporal_maximum_exists_unique
end AdS4CFT3.DiskQES.Covariant
