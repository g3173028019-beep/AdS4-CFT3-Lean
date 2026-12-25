import AdS4CFT3.DiskQESCovariantTemporalMaximumPositiveGap
import AdS4CFT3.DiskQESCovariantTemporalScaleWorkDerivative
import AdS4CFT3.DiskQESAngularVanishingPrimalRegularizerSequence

/-! # Actual optimal temporal scale work is finite without a uniform gap

The fixed-spatial nonlinear weak temporal maximizer has positive
determinant a.e. The true scale-toward-zero variation gives the
nonnegative density αQ/(t²√D), the physical temporal momentum
paired with its own gradient. Finite affine entropy work bounds
every actual scale difference quotient from above. Actual
Fatou then gives an integrable exact scale-work density and the
same finite upper bound, without assuming uniform spacelikeness
or L² temporal conjugate momenta.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def weakTemporalScaleWorkDensity (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  redshift (measuredGraphHeight h x)*temporalQuadratic x.1 (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)/
      (x.1^2*sqrt (weakTemporalDeterminant h u x))

theorem weak_temporal_scale_work_aemeasurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert):
    AEMeasurable (weakTemporalScaleWorkDensity h u) diskMeasure := by
  have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have Z:Measurable (fun s:ℝ=>redshift s):=by unfold redshift;fun_prop
  have R:=H.measuredR
  have A:=H.measuredA
  have U:=weak_unweighted_radial_measurable u
  have V:=weak_unweighted_angular_measurable u
  have K0:AEMeasurable (fun x:ℝ×ℝ=>K x.1 (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=
    (B.aemeasurable.mul (U.pow_const (2:ℕ))).add ((V.pow_const (2:ℕ)).div B.aemeasurable)
  have J:AEMeasurable (fun x:ℝ×ℝ=>minor (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=(R.mul V).sub (A.mul U)
  have α:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)) diskMeasure:=
    Z.comp_aemeasurable H.measuredHeight.aemeasurable
  unfold weakTemporalScaleWorkDensity temporalQuadratic
  exact (α.mul (K0.add (J.pow_const (2:ℕ)))).div ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul
    (continuous_sqrt.measurable.comp_aemeasurable (weak_temporal_determinant_aemeasurable H u)))

theorem weak_temporal_scale_work_nonnegative (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert):
    0≤ᵐ[diskMeasure] weakTemporalScaleWorkDensity h u := by
  filter_upwards [ae_actual_depth] with x T
  unfold weakTemporalScaleWorkDensity
  exact div_nonneg (mul_nonneg (temporal_redshift_positive _).le (temporal_quadratic_nonneg T _ _ _ _))
    (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))

theorem vanishing_temporal_scale_parameter_pos_limit:
    Tendsto vanishingPrimalRegularizer atTop (𝓝[>] (0:ℝ)) := by
  rw [nhdsWithin]
  exact tendsto_inf.mpr ⟨vanishing_primal_regularizer_limit,tendsto_principal.mpr
    (Eventually.of_forall fun n=>vanishing_primal_regularizer_pos n)⟩

theorem actual_fixed_spatial_temporal_maximum_scale_work_bound {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀v∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps v):
    Integrable (weakTemporalScaleWorkDensity h u.1) diskMeasure ∧
      (∫x,weakTemporalScaleWorkDensity h u.1 x ∂diskMeasure)≤eps*inner ℝ F (periodicHeightOperator S.shape P u) := by
  have D:=actual_fixed_spatial_temporal_maximum_positive_gap S P F eps u U M
  let s:=vanishingPrimalRegularizer
  have S0(n:ℕ):0<s n:=vanishing_primal_regularizer_pos n
  have S1(n:ℕ):s n≤1:=by
    unfold s vanishingPrimalRegularizer
    exact (div_le_one (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by linarith only [(Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ))])
  let v:=fun n:ℕ=>(1-s n) • u
  have V(n:ℕ):v n∈periodicTemporalDomain S.shape P:=weak_temporal_scaled_feasible U (S0 n).le (S1 n)
  let f:=fun n (x:ℝ×ℝ)=>(weakTemporalLossDensity h u.1 x-weakTemporalLossDensity h (v n).1 x)/s n
  have I0:=actual_weak_temporal_loss_integrable S U
  have I(n:ℕ):Integrable (f n) diskMeasure:=(I0.sub (actual_weak_temporal_loss_integrable S (V n))).div_const _
  have NN(n:ℕ):0≤ᵐ[diskMeasure] f n:=by
    filter_upwards [weak_temporal_scale_loss_gain (h:=h) (u:=u.1) (S0 n).le (S1 n)] with x X
    exact div_nonneg X.1 (S0 n).le
  let W:=eps*inner ℝ F (periodicHeightOperator S.shape P u)
  have K(n:ℕ):(∫x,f n x ∂diskMeasure)≤W:=by
    unfold f
    rw [integral_div,integral_sub I0 (actual_weak_temporal_loss_integrable S (V n))]
    apply (div_le_iff₀ (S0 n)).mpr
    have O:=M (v n) (V n)
    have Q:periodicHeightOperator S.shape P (v n)=(1-s n) • periodicHeightOperator S.shape P u:=by
      unfold v;rw [map_smul]
    unfold actualWeakTemporalNegativeScore at O
    rw [Q,real_inner_smul_right,←mul_assoc eps (1-s n),mul_comm eps (1-s n),mul_assoc (1-s n) eps] at O
    change actualWeakTemporalLoss h u.1-W≤actualWeakTemporalLoss h (v n).1-(1-s n)*W at O
    change actualWeakTemporalLoss h u.1-actualWeakTemporalLoss h (v n).1≤W*s n
    nlinarith only [O]
  have W0:0≤W:=(integral_nonneg_of_ae (NN 0)).trans (K 0)
  have XR:∀ᵐx ∂diskMeasure,∀n,weakUnweightedR (v n).1 x=(1-s n)*weakUnweightedR u.1 x:=
    ae_all_iff.mpr fun n=>(weak_temporal_unweighted_scale (1-s n) u.1).1
  have XA:∀ᵐx ∂diskMeasure,∀n,weakUnweightedA (v n).1 x=(1-s n)*weakUnweightedA u.1 x:=
    ae_all_iff.mpr fun n=>(weak_temporal_unweighted_scale (1-s n) u.1).2
  have L:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (f n x)) atTop
      (𝓝 (ENNReal.ofReal (weakTemporalScaleWorkDensity h u.1 x))):=by
    filter_upwards [XR,XA,D,ae_actual_depth] with x R A D0 T
    have E:=temporal_scale_loss_quotient_limit T (measuredGraphHeight h x)
      (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR u.1 x) (weakUnweightedA u.1 x) D0
    have B:=E.comp vanishing_temporal_scale_parameter_pos_limit
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply B.congr
    intro n
    unfold f weakTemporalLossDensity
    rw [R n,A n]
    rfl
  have F0:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure) (f:=fun n x=>ENNReal.ofReal (f n x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (I n).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (f n x)) atTop ∂diskMeasure)=
      ∫⁻x,ENNReal.ofReal (weakTemporalScaleWorkDensity h u.1 x) ∂diskMeasure:=by
    apply lintegral_congr_ae
    filter_upwards [L] with x X
    exact X.liminf_eq
  have E1:∀n,(∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure)≤ENNReal.ofReal W:=fun n=>by
    rw [←ofReal_integral_eq_lintegral_ofReal (I n) (NN n)]
    exact ENNReal.ofReal_le_ofReal (K n)
  have Q:(liminf (fun n=>∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure) atTop)≤ENNReal.ofReal W:=by
    apply liminf_le_of_frequently_le'
    exact (Eventually.of_forall E1).frequently
  rw [E0] at F0
  have L0:=F0.trans Q
  have N:=weak_temporal_scale_work_nonnegative h u.1
  have J:Integrable (weakTemporalScaleWorkDensity h u.1) diskMeasure:=
    ⟨(weak_temporal_scale_work_aemeasurable S.shape u.1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal N).mpr (L0.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal J N] at L0
  exact ⟨J,(ENNReal.ofReal_le_ofReal_iff W0).mp L0⟩

#print axioms actual_fixed_spatial_temporal_maximum_scale_work_bound
end AdS4CFT3.DiskQES.Covariant
