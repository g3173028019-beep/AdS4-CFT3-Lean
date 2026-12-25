import AdS4CFT3.DiskQESCovariantWeakTemporalSegment

/-! # Actual optimal temporal normal's full feasible-direction variational inequality

For any genuine feasible periodic weak temporal competitor,
the exact pointwise directional momentum along its difference
from the optimum is integrable. Use the positive endpoint
loss excess over the actual difference quotients: its
integral is uniformly bounded by the endpoint score gap,
because the optimum minimizes the actual negative score.
Fatou on this nonnegative excess proves the signed momentum
integral exists and dominates the corresponding affine
state-work difference. No uniform gap, smooth graph, or
unjustified two-sided tangent directions are needed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

set_option maxHeartbeats 600000 in
theorem actual_fixed_spatial_temporal_variational_inequality {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u v : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (V : v∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w):
    Integrable (weakTemporalDirectionalMomentum h u.1 v.1) diskMeasure ∧
      eps*inner ℝ F (periodicHeightOperator S.shape P (v-u))≤
      ∫x,weakTemporalDirectionalMomentum h u.1 v.1 x ∂diskMeasure := by
  have D:=actual_fixed_spatial_temporal_maximum_positive_gap S P F eps u U M
  let s:=vanishingPrimalRegularizer
  have S0(n:ℕ):0<s n:=vanishing_primal_regularizer_pos n
  have S1(n:ℕ):s n≤1:=by
    unfold s vanishingPrimalRegularizer
    exact (div_le_one (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by linarith only [(Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ))])
  let w:=fun n:ℕ=>(1-s n) • u+s n • v
  have W(n:ℕ):w n∈periodicTemporalDomain S.shape P:=weak_temporal_spacelike_segment U V (S0 n).le (S1 n)
  let f:=fun n=>weakTemporalSegmentExcess h u.1 v.1 (s n)
  let E:=fun x=>weakTemporalLossDensity h v.1 x-weakTemporalLossDensity h u.1 x
  let g:=fun x=>E x-weakTemporalDirectionalMomentum h u.1 v.1 x
  have I0:=actual_weak_temporal_loss_integrable S U
  have I1:=actual_weak_temporal_loss_integrable S V
  have I2(n:ℕ):Integrable (weakTemporalLossDensity h (w n).1) diskMeasure:=actual_weak_temporal_loss_integrable S (W n)
  have IE:Integrable E diskMeasure:=I1.sub I0
  have I(n:ℕ):Integrable (f n) diskMeasure:=IE.sub ((I2 n).sub I0 |>.div_const _)
  have NN(n:ℕ):0≤ᵐ[diskMeasure] f n:=weak_temporal_segment_excess_nonnegative U V (S0 n) (S1 n)
  let K:=eps*inner ℝ F (periodicHeightOperator S.shape P (v-u))
  let J:=actualWeakTemporalLoss h v.1-actualWeakTemporalLoss h u.1-K
  have J0:∀n,(∫x,f n x ∂diskMeasure)≤J:=by
    intro n
    change (∫x,(weakTemporalLossDensity h v.1 x-weakTemporalLossDensity h u.1 x)-
      (weakTemporalLossDensity h (w n).1 x-weakTemporalLossDensity h u.1 x)/s n ∂diskMeasure)≤J
    rw [integral_sub,integral_sub I1 I0,integral_div,integral_sub (I2 n) I0]
    · unfold J
      change actualWeakTemporalLoss h v.1-actualWeakTemporalLoss h u.1-
        (actualWeakTemporalLoss h (w n).1-actualWeakTemporalLoss h u.1)/s n≤_
      have O:=M (w n) (W n)
      unfold actualWeakTemporalNegativeScore w at O
      rw [map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right] at O
      have Q:K*s n≤actualWeakTemporalLoss h (w n).1-actualWeakTemporalLoss h u.1:=by
        unfold K
        rw [map_sub,inner_sub_right]
        nlinarith only [O]
      have R:K≤(actualWeakTemporalLoss h (w n).1-actualWeakTemporalLoss h u.1)/s n:=(le_div_iff₀ (S0 n)).mpr Q
      linarith only [R]
    · exact IE
    · exact ((I2 n).sub I0).div_const _
  have JN:0≤J:=(integral_nonneg_of_ae (NN 0)).trans (J0 0)
  have XR:∀ᵐx ∂diskMeasure,∀n,weakUnweightedR (w n).1 x=(1-s n)*weakUnweightedR u.1 x+s n*weakUnweightedR v.1 x:=
    ae_all_iff.mpr fun n=>(weak_temporal_unweighted_segment (s n) u.1 v.1).1
  have XA:∀ᵐx ∂diskMeasure,∀n,weakUnweightedA (w n).1 x=(1-s n)*weakUnweightedA u.1 x+s n*weakUnweightedA v.1 x:=
    ae_all_iff.mpr fun n=>(weak_temporal_unweighted_segment (s n) u.1 v.1).2
  have V0:∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v.1 x:=V
  have L:∀ᵐx ∂diskMeasure,Tendsto (fun n=>f n x) atTop (𝓝 (g x)):=by
    filter_upwards [XR,XA,D,V0,ae_actual_depth] with x R A D0 V1 T
    have Z:=temporal_direction_loss_quotient_limit T (measuredGraphHeight h x)
      (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR u.1 x) (weakUnweightedA u.1 x)
      (weakUnweightedR v.1 x) (weakUnweightedA v.1 x) D0 V1
    have H:=Z.comp vanishing_temporal_scale_parameter_pos_limit
    have C:= (tendsto_const_nhds (x:=E x) (f:=atTop)).sub H
    apply C.congr
    intro n
    have Rn:=R n
    have An:=A n
    change weakUnweightedR ((1-s n) • u.1+s n • v.1) x=(1-s n)*weakUnweightedR u.1 x+s n*weakUnweightedR v.1 x at Rn
    change weakUnweightedA ((1-s n) • u.1+s n • v.1) x=(1-s n)*weakUnweightedA u.1 x+s n*weakUnweightedA v.1 x at An
    unfold f weakTemporalSegmentExcess E weakTemporalLossDensity
    rw [Rn,An] <;> rfl
  have N:0≤ᵐ[diskMeasure] g:=by
    have N0:∀ᵐx ∂diskMeasure,∀n,0≤f n x:=ae_all_iff.mpr NN
    filter_upwards [L,N0] with x R A
    exact ge_of_tendsto R (Eventually.of_forall A)
  have LM:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (f n x)) atTop (𝓝 (ENNReal.ofReal (g x))):=by
    filter_upwards [L] with x X
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp X
  have F0:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure) (f:=fun n x=>ENNReal.ofReal (f n x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (I n).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (f n x)) atTop ∂diskMeasure)=∫⁻x,ENNReal.ofReal (g x) ∂diskMeasure:=by
    apply lintegral_congr_ae
    filter_upwards [LM] with x X
    exact X.liminf_eq
  have E1:∀n,(∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure)≤ENNReal.ofReal J:=fun n=>by
    rw [←ofReal_integral_eq_lintegral_ofReal (I n) (NN n)]
    exact ENNReal.ofReal_le_ofReal (J0 n)
  have Q:(liminf (fun n=>∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure) atTop)≤ENNReal.ofReal J:=by
    apply liminf_le_of_frequently_le'
    exact (Eventually.of_forall E1).frequently
  rw [E0] at F0
  have L0:=F0.trans Q
  have IG:Integrable g diskMeasure:=
    ⟨(IE.aemeasurable.sub (weak_temporal_directional_momentum_aemeasurable S.shape u.1 v.1)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal N).mpr (L0.trans_lt ENNReal.ofReal_lt_top)⟩
  have M0:Integrable (weakTemporalDirectionalMomentum h u.1 v.1) diskMeasure:=by
    apply (IE.sub IG).congr
    exact ae_of_all _ fun x=>by change E x-(E x-weakTemporalDirectionalMomentum h u.1 v.1 x)=_;ring
  rw [←ofReal_integral_eq_lintegral_ofReal IG N] at L0
  have B0: (∫x,g x ∂diskMeasure)≤J:=(ENNReal.ofReal_le_ofReal_iff JN).mp L0
  unfold g E at B0
  rw [integral_sub IE M0,integral_sub I1 I0] at B0
  unfold J at B0
  change actualWeakTemporalLoss h v.1-actualWeakTemporalLoss h u.1-
    (∫x,weakTemporalDirectionalMomentum h u.1 v.1 x ∂diskMeasure)≤_ at B0
  exact ⟨M0,by linarith only [B0]⟩

#print axioms actual_fixed_spatial_temporal_variational_inequality
end AdS4CFT3.DiskQES.Covariant
