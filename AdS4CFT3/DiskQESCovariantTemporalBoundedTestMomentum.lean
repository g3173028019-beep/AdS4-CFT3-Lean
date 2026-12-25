import AdS4CFT3.DiskQESCovariantTemporalTwoSidedStationarity

/-! # Genuine integrable momentum pairing for bounded scaled tests

The optimum's L¹ conjugate Gram norm controls its true physical
temporal momentum against any test whose weighted two-gradient
size is essentially bounded, irrespective of whether this
test is presently a feasible two-sided variation. With bounded
redshift and spatial Gram the comparison has a finite coefficient.
This allows a genuine local weak equation once compact support
and a local positive causal gap supply admissibility.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem temporal_physical_pair_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d M : ℝ) (M0 : 0≤M) (K0 : K t c d≤M^2*t^2)
    (D : 0<determinant t h p q a b):
    |redshift h*temporalBilinear t p q a b c d/(t^2*sqrt (determinant t h p q a b))|≤
      (sqrt (redshift h*spatialGramFactor t p q)*M)*temporalDualSize t h p q a b := by
  let α:=redshift h
  let C:=spatialGramFactor t p q
  let x:=temporalQuadratic t p q a b
  let y:=temporalQuadratic t p q c d
  let z:=determinant t h p q a b
  have R:0<α:=temporal_redshift_positive h
  have C0:0<C:=spatial_gram_factor_pos T p q
  have X:0≤x:=temporal_quadratic_nonneg T p q a b
  have Y:0≤y:=temporal_quadratic_nonneg T p q c d
  have Z:0<sqrt z:=sqrt_pos.mpr D
  have K1:y≤C*(M^2*t^2):=(temporal_quadratic_upper_spatial_gram T p q c d).trans (mul_le_mul_of_nonneg_left K0 C0.le)
  have K2:sqrt y≤sqrt C*(M*t):=by
    have L:=sqrt_le_sqrt K1
    rw [sqrt_mul C0.le,sqrt_mul (sq_nonneg M),sqrt_sq M0,sqrt_sq T.1.le] at L
    exact L
  have A:|temporalBilinear t p q a b c d|≤sqrt x*(sqrt C*(M*t)):=
    (temporal_bilinear_cauchy T p q a b c d).trans (mul_le_mul_of_nonneg_left K2 (sqrt_nonneg _))
  have B:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A R.le) (mul_nonneg (sq_nonneg t) Z.le)
  rw [abs_div,abs_mul,abs_of_nonneg R.le,abs_of_nonneg (mul_nonneg (sq_nonneg t) Z.le)]
  unfold temporalDualSize
  change α*|temporalBilinear t p q a b c d|/(t^2*sqrt z)≤(sqrt (α*C)*M)*(sqrt (α*x)/(t*sqrt z))
  have E:α*(sqrt x*(sqrt C*(M*t)))/(t^2*sqrt z)=
    (sqrt (α*C)*M)*(sqrt (α*x)/(t*sqrt z)):=by
    rw [sqrt_mul R.le,sqrt_mul R.le]
    field_simp [T.1.ne',Z.ne']
    nlinarith only [congrArg (fun k=>sqrt x*M*k) (sq_sqrt R.le)]
  exact B.trans_eq E

def weakTemporalBoundedScaledTest (z : DiskEnergyHilbert) (M : ℝ):Prop:=
  ∀ᵐx ∂diskMeasure,K x.1 (weakUnweightedR z x) (weakUnweightedA z x)≤M^2*x.1^2

theorem weak_temporal_momentum_pair_aemeasurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u z : DiskEnergyHilbert):
    AEMeasurable (weakTemporalMomentumPair h u z) diskMeasure:=
  (weak_temporal_directional_momentum_aemeasurable H u (u+z)).congr
    (weak_temporal_momentum_pair_add_direction h u z)

theorem actual_fixed_spatial_temporal_bounded_test_pair_integrable {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w)
    (z : DiskEnergyHilbert) {m : ℝ} (m0 : 0≤m) (Z : weakTemporalBoundedScaledTest z m):
    Integrable (weakTemporalMomentumPair h u.1 z) diskMeasure := by
  have D:=actual_fixed_spatial_temporal_maximum_positive_gap S P F eps u U M
  have G:=actual_fixed_spatial_temporal_maximum_dual_size_integrable S P F eps u U M
  have I:Integrable (fun x=>sqrt (hi*(1+B))*m*weakTemporalDualSize h u.1 x) diskMeasure:=G.const_mul _
  apply I.mono' (weak_temporal_momentum_pair_aemeasurable S.shape u.1 z).aestronglyMeasurable
  unfold weakTemporalBoundedScaledTest at Z
  filter_upwards [D,Z,S.scaledBound,S.redshiftUpper,ae_actual_depth] with x D0 Z0 C0 α0 T
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let H:=measuredGraphHeight h x
  have A:=temporal_physical_pair_bound T H p q (weakUnweightedR u.1 x) (weakUnweightedA u.1 x)
    (weakUnweightedR z x) (weakUnweightedA z x) m m0 Z0 D0
  have C:spatialGramFactor x.1 p q≤1+B:=by unfold spatialGramFactor;linarith only [C0]
  have L: sqrt (redshift H*spatialGramFactor x.1 p q)≤sqrt (hi*(1+B)):=
    sqrt_le_sqrt (mul_le_mul α0 C (spatial_gram_factor_pos T p q).le S.redshiftUpperPos.le)
  have N:0≤weakTemporalDualSize h u.1 x:=by
    unfold weakTemporalDualSize temporalDualSize
    exact div_nonneg (sqrt_nonneg _) (mul_nonneg T.1.le (sqrt_nonneg _))
  rw [Real.norm_eq_abs]
  exact A.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L m0) N)

#print axioms actual_fixed_spatial_temporal_bounded_test_pair_integrable
end AdS4CFT3.DiskQES.Covariant
