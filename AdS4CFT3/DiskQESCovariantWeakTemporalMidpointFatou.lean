import AdS4CFT3.DiskQESCovariantWeakTemporalLoss

/-! # Exact strong midpoint bound and lower semicontinuity of weak temporal loss

The true determinant midpoint gain gives a positive multiple of
the actual two-component weighted Hilbert distance squared.
On the closed-spacelike domain the exact relative loss is
nonnegative. Common a.e. convergence subsequences of true
weighted Hilbert components and ordinary determinant continuity,
including zero determinants, permit a genuine Fatou lower
bound. This is the direct method appropriate to the finite
temporal normal maximization, not an artificial regularizer.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_weak_temporal_loss_midpoint_pointwise {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h):
    ∀ᵐx ∂diskMeasure,
      weakTemporalLossDensity h ((1/2:ℝ) • (u+v)) x+
        lo/(8*sqrt (1+B))*actualWeakEnergySquareDensity (u-v) x≤
        (weakTemporalLossDensity h u x+weakTemporalLossDensity h v x)/2 := by
  obtain ⟨M1,M2⟩:=weak_temporal_unweighted_midpoint u v
  obtain ⟨D1,D2⟩:=weak_temporal_unweighted_sub u v
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x at V
  filter_upwards [U,V,M1,M2,D1,D2,S.scaledBound,S.redshiftLower,weak_temporal_K_physical_density_exact (u-v),ae_actual_depth]
    with x X Y M0 M3 D0 D3 C0 α0 K0 T
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let z:=measuredGraphHeight h x
  let a:=weakUnweightedR u x
  let b:=weakUnweightedA u x
  let c:=weakUnweightedR v x
  let d:=weakUnweightedA v x
  have P:=spatial_gram_factor_pos T p q
  have B1:sqrt (spatialGramFactor x.1 p q)≤sqrt (1+B):=sqrt_le_sqrt (by unfold spatialGramFactor;linarith only [C0])
  have A1:lo/(8*sqrt (1+B))≤redshift z/(8*sqrt (spatialGramFactor x.1 p q)):=by
    apply le_trans (div_le_div_of_nonneg_left S.redshiftLowerPos.le
      (mul_pos (by norm_num) (sqrt_pos.mpr P)) (mul_le_mul_of_nonneg_left B1 (by norm_num)))
    exact div_le_div_of_nonneg_right α0 (by positivity)
  have H:=temporal_physical_loss_strong_midpoint T z p q a b c d X Y
  have E:K x.1 (a-c) (b-d)≤temporalQuadratic x.1 p q (a-c) (b-d):=by
    unfold temporalQuadratic;exact le_add_of_nonneg_right (sq_nonneg _)
  have W:lo/(8*sqrt (1+B))*actualWeakEnergySquareDensity (u-v) x≤
      redshift z*temporalQuadratic x.1 p q (a-c) (b-d)/(8*sqrt (spatialGramFactor x.1 p q)*x.1^2):=by
    rw [←K0,D0,D3]
    change lo/(8*sqrt (1+B))*(K x.1 (a-c) (b-d)/x.1^2)≤_
    have E0:lo/(8*sqrt (1+B))*(K x.1 (a-c) (b-d)/x.1^2) ≤ redshift z/(8*sqrt (spatialGramFactor x.1 p q))*(K x.1 (a-c) (b-d)/x.1^2):=
      mul_le_mul_of_nonneg_right A1 (div_nonneg (K_nonneg T (a-c) (b-d)) (sq_nonneg x.1))
    have E1:redshift z/(8*sqrt (spatialGramFactor x.1 p q))*(K x.1 (a-c) (b-d)/x.1^2) ≤ redshift z/(8*sqrt (spatialGramFactor x.1 p q))*(temporalQuadratic x.1 p q (a-c) (b-d)/x.1^2):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right E (sq_nonneg x.1))
      (div_nonneg (temporal_redshift_positive z).le (mul_nonneg (by norm_num : (0:ℝ)≤8) (sqrt_nonneg _)))
    exact E0.trans (E1.trans_eq (by ring))
  unfold weakTemporalLossDensity
  rw [M0,M3]
  change temporalPhysicalLoss x.1 z p q ((a+c)/2) ((b+d)/2)+_≤_
  linarith only [H,W]

theorem actual_weak_temporal_loss_midpoint {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h):
    actualWeakTemporalLoss h ((1/2:ℝ) • (u+v))+lo/(8*sqrt (1+B))*‖u-v‖^2≤
      (actualWeakTemporalLoss h u+actualWeakTemporalLoss h v)/2 := by
  have I:=actual_weak_temporal_loss_integrable S U
  have J:=actual_weak_temporal_loss_integrable S V
  have K:=actual_weak_temporal_loss_integrable S (weak_temporal_spacelike_midpoint U V)
  have W:Integrable (fun x=>lo/(8*sqrt (1+B))*actualWeakEnergySquareDensity (u-v) x) diskMeasure:=
    (actual_weak_energy_square_density_integrable (u-v)).const_mul _
  have R:=integral_mono_ae (K.add W) ((I.add J).div_const 2) (actual_weak_temporal_loss_midpoint_pointwise S U V)
  change (∫x, weakTemporalLossDensity h ((1/2:ℝ) • (u+v)) x+lo/(8*sqrt (1+B))*actualWeakEnergySquareDensity (u-v) x ∂diskMeasure) ≤
    ∫x, (weakTemporalLossDensity h u x+weakTemporalLossDensity h v x)/2 ∂diskMeasure at R
  rw [integral_add K W,integral_const_mul,actual_weak_energy_square_density_integral,integral_div,integral_add I J] at R
  exact R

theorem weak_temporal_loss_density_continuous_point (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ):
    Continuous (fun v:ℝ×ℝ=>temporalPhysicalLoss x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x) v.1 v.2) := by
  have C:=weak_temporal_determinant_continuous_point h x
  unfold temporalPhysicalLoss
  exact (continuous_const.sub (continuous_sqrt.comp C)).div_const _

theorem temporal_loss_component_limit (t h p q : ℝ)
    {r a : ℕ→ℝ} {R A : ℝ} (L : Tendsto r atTop (𝓝 R)) (M : Tendsto a atTop (𝓝 A)):
    Tendsto (fun n=>temporalPhysicalLoss t h p q (r n) (a n)) atTop
      (𝓝 (temporalPhysicalLoss t h p q R A)) := by
  have E:Tendsto (fun n=>K t (r n) (a n)) atTop (𝓝 (K t R A)):=by
    unfold K
    exact ((L.pow 2).const_mul (ang t)).add ((M.pow 2).div_const (ang t))
  have F:Tendsto (fun n=>minor p q (r n) (a n)) atTop (𝓝 (minor p q R A)):=by
    unfold minor
    exact (M.const_mul p).sub (L.const_mul q)
  have G:Tendsto (fun n=>determinant t h p q (r n) (a n)) atTop (𝓝 (determinant t h p q R A)):=by
    unfold determinant
    have C:Tendsto (fun _:ℕ=>1+K t p q) atTop (𝓝 (1+K t p q)):=tendsto_const_nhds
    exact (C.sub (E.const_mul (redshift h))).sub ((F.pow 2).const_mul (redshift h))
  unfold temporalPhysicalLoss
  have C:Tendsto (fun _:ℕ=>sqrt (spatialGramFactor t p q)) atTop (𝓝 (sqrt (spatialGramFactor t p q))):=tendsto_const_nhds
  exact (C.sub (continuous_sqrt.continuousAt.tendsto.comp G)).div_const (t^2)

theorem actual_weak_temporal_loss_fatou {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert} {m : ℝ}
    (U : ∀n,u n∈weakTemporalSpacelikeDomain h) (L : Tendsto u atTop (𝓝 v))
    (M : Tendsto (fun n=>actualWeakTemporalLoss h (u n)) atTop (𝓝 m)):
    actualWeakTemporalLoss h v≤m := by
  have V:v∈weakTemporalSpacelikeDomain h:=(weak_temporal_spacelike_closed h).mem_of_tendsto L (Eventually.of_forall U)
  obtain ⟨r,R,A⟩:=weak_temporal_unweighted_ae_subsequence L
  let f:=fun n=>weakTemporalLossDensity h (u (r n))
  have I(n:ℕ):Integrable (f n) diskMeasure:=actual_weak_temporal_loss_integrable S (U (r n))
  have J:=actual_weak_temporal_loss_integrable S V
  have N(n:ℕ):0≤ᵐ[diskMeasure] f n:=weak_temporal_loss_nonnegative (U (r n))
  have N0:0≤ᵐ[diskMeasure] weakTemporalLossDensity h v:=weak_temporal_loss_nonnegative V
  have D:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (f n x)) atTop
      (𝓝 (ENNReal.ofReal (weakTemporalLossDensity h v x))) := by
    filter_upwards [A] with x X
    unfold f weakTemporalLossDensity
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (temporal_loss_component_limit x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x) X.1 X.2)
  have H:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure)
    (f:=fun n x=>ENNReal.ofReal (f n x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (I n).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (f n x)) atTop ∂diskMeasure)=
      ENNReal.ofReal (actualWeakTemporalLoss h v):=by
    unfold actualWeakTemporalLoss
    rw [ofReal_integral_eq_lintegral_ofReal J N0]
    apply lintegral_congr_ae
    filter_upwards [D] with x X
    exact X.liminf_eq
  have E1:(fun n=>∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure)=
      fun n=>ENNReal.ofReal (actualWeakTemporalLoss h (u (r n))):=by
    funext n
    exact (ofReal_integral_eq_lintegral_ofReal (I n) (N n)).symm
  have C:Tendsto (fun n=>ENNReal.ofReal (actualWeakTemporalLoss h (u (r n)))) atTop (𝓝 (ENNReal.ofReal m)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (M.comp R.tendsto_atTop)
  rw [E0,E1,C.liminf_eq] at H
  have M0:0≤m:=ge_of_tendsto M (Eventually.of_forall fun n=>integral_nonneg_of_ae (weak_temporal_loss_nonnegative (U n)))
  exact (ENNReal.ofReal_le_ofReal_iff M0).mp H

#print axioms actual_weak_temporal_loss_midpoint
#print axioms actual_weak_temporal_loss_fatou
end AdS4CFT3.DiskQES.Covariant
