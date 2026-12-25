import AdS4CFT3.DiskQESCovariantTemporalVariationalCharacterization
import AdS4CFT3.DiskQESCovariantTemporalBilinearCauchy

/-! # Exact two-sided temporal stationarity for admissible weak directions

The fixed-spatial weak optimum obeys its genuine linear Euler
pairing on every temporal direction whose positive and negative
moves are both admissible. The signed actual momentum pairing
is Lebesgue integrable, and the supplied affine quantum-state
work is exactly reproduced. An explicit pointwise condition
in terms of the local causal radius suffices for both signs.
This does not assert unrestricted variations when the a.e.
causal gap is nonuniform.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def weakTemporalMomentumPair (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  redshift (measuredGraphHeight h x)*temporalBilinear x.1 (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x) (weakUnweightedR z x) (weakUnweightedA z x)/
      (x.1^2*sqrt (weakTemporalDeterminant h u x))

theorem weak_temporal_unweighted_add (u z : DiskEnergyHilbert):
    weakUnweightedR (u+z)=ᵐ[diskMeasure] (fun x=>weakUnweightedR u x+weakUnweightedR z x) ∧
    weakUnweightedA (u+z)=ᵐ[diskMeasure] fun x=>weakUnweightedA u x+weakUnweightedA z x := by
  constructor
  · filter_upwards [Lp.coeFn_add (u 0) (z 0)] with x X
    unfold weakUnweightedR
    change ((u 0+z 0) x)/sqrt (radialWeight x.1)=_
    rw [X,Pi.add_apply,add_div]
  · filter_upwards [Lp.coeFn_add (u 1) (z 1)] with x X
    unfold weakUnweightedA
    change ((u 1+z 1) x)/sqrt (angularWeight x.1)=_
    rw [X,Pi.add_apply,add_div]

theorem weak_temporal_momentum_pair_add_direction (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert):
    weakTemporalDirectionalMomentum h u (u+z)=ᵐ[diskMeasure] weakTemporalMomentumPair h u z := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_add u z
  filter_upwards [R,A] with x X Y
  unfold weakTemporalDirectionalMomentum temporalDirectionalMomentum weakTemporalMomentumPair weakTemporalDeterminant
  rw [X,Y,add_sub_cancel_left,add_sub_cancel_left]

theorem weak_temporal_momentum_pair_sub_direction (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert):
    weakTemporalDirectionalMomentum h u (u-z)=ᵐ[diskMeasure] (fun x=> -weakTemporalMomentumPair h u z x) := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_sub u z
  filter_upwards [R,A] with x X Y
  unfold weakTemporalDirectionalMomentum temporalDirectionalMomentum weakTemporalMomentumPair weakTemporalDeterminant
  rw [X,Y]
  unfold temporalBilinear minor
  ring

def weakTemporalSmallGapDirection (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert):Prop:=
  ∀ᵐx ∂diskMeasure,
    sqrt (redshift (measuredGraphHeight h x)*temporalQuadratic x.1 (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR u x) (weakUnweightedA u x))+
    sqrt (redshift (measuredGraphHeight h x)*temporalQuadratic x.1 (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR z x) (weakUnweightedA z x))≤
      sqrt (spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x))

theorem actual_weak_temporal_small_gap_direction_feasible {h : ℝ→ℝ→ℝ} {u z : DiskEnergyHilbert}
    (H : weakTemporalSmallGapDirection h u z):
    u+z∈weakTemporalSpacelikeDomain h ∧ u-z∈weakTemporalSpacelikeDomain h := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_add u z
  obtain ⟨C,D⟩:=weak_temporal_unweighted_sub u z
  change (∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h (u+z) x) ∧
      (∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h (u-z) x)
  unfold weakTemporalSmallGapDirection at H
  constructor
  · filter_upwards [H,R,A,ae_actual_depth] with x X Y Z T
    unfold weakTemporalDeterminant
    rw [Y,Z]
    exact (temporal_direction_small_gap_feasible T _ _ _ _ _ _ _ X).1
  · filter_upwards [H,C,D,ae_actual_depth] with x X Y Z T
    unfold weakTemporalDeterminant
    rw [Y,Z]
    exact (temporal_direction_small_gap_feasible T _ _ _ _ _ _ _ X).2

theorem actual_fixed_spatial_temporal_two_sided_stationarity {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u z : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (V : u+z∈periodicTemporalDomain S.shape P) (W : u-z∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w):
    Integrable (weakTemporalMomentumPair h u.1 z.1) diskMeasure ∧
      (∫x,weakTemporalMomentumPair h u.1 z.1 x ∂diskMeasure)=
        eps*inner ℝ F (periodicHeightOperator S.shape P z) := by
  obtain ⟨I,A⟩:=actual_fixed_spatial_temporal_variational_inequality S P F eps u (u+z) U V M
  obtain ⟨J,B0⟩:=actual_fixed_spatial_temporal_variational_inequality S P F eps u (u-z) U W M
  have X:=weak_temporal_momentum_pair_add_direction h u.1 z.1
  have Y:=weak_temporal_momentum_pair_sub_direction h u.1 z.1
  have I0:Integrable (weakTemporalMomentumPair h u.1 z.1) diskMeasure:=I.congr X
  refine ⟨I0,le_antisymm ?_ ?_⟩
  · rw [show u-z-u = -z by abel,map_neg,inner_neg_right] at B0
    change eps*(-inner ℝ F (periodicHeightOperator S.shape P z))≤
      ∫x,weakTemporalDirectionalMomentum h u.1 (u.1-z.1) x ∂diskMeasure at B0
    rw [integral_congr_ae Y,integral_neg] at B0
    linarith only [B0]
  · rw [show u+z-u=z by abel] at A
    change eps*inner ℝ F (periodicHeightOperator S.shape P z)≤
      ∫x,weakTemporalDirectionalMomentum h u.1 (u.1+z.1) x ∂diskMeasure at A
    rw [integral_congr_ae X] at A
    exact A

theorem actual_fixed_spatial_temporal_small_gap_stationarity {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u z : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (H : weakTemporalSmallGapDirection h u.1 z.1)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w):
    Integrable (weakTemporalMomentumPair h u.1 z.1) diskMeasure ∧
      (∫x,weakTemporalMomentumPair h u.1 z.1 x ∂diskMeasure)=eps*inner ℝ F (periodicHeightOperator S.shape P z) := by
  obtain ⟨V,W⟩:=actual_weak_temporal_small_gap_direction_feasible H
  exact actual_fixed_spatial_temporal_two_sided_stationarity S P F eps u z U V W M

#print axioms actual_fixed_spatial_temporal_two_sided_stationarity
end AdS4CFT3.DiskQES.Covariant
