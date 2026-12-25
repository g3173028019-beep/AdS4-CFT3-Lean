import AdS4CFT3.DiskQESCovariantWeakTemporalDomain
import AdS4CFT3.DiskQESAngularWeakEnergyNormFatou

/-! # Exact coercive weak temporal loss at a fixed bounded spatial shape

The actual physical temporal determinant and its loss are evaluated
on the measured complete weighted Hilbert gradient. A fixed
spatial graph with bounded scaled Gram and bounded log-radius
has positive lower/upper redshift bounds. Consequently the exact
temporal loss is finite on every genuine closed-spacelike weak
gradient and is bounded above and below by positive multiples
of its actual squared energy norm. This is a physical temporal
coercivity result, unlike the spatial square-root area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

structure FixedSpatialTemporalBounds (h : ℝ→ℝ→ℝ) (B lo hi : ℝ) : Prop where
  shape : PhysicalFiniteGraph h
  scaledNonneg : 0≤B
  redshiftLowerPos : 0<lo
  redshiftUpperPos : 0<hi
  scaledBound : spatialGraphScaledSlopeBound h B
  redshiftLower : ∀ᵐx ∂diskMeasure,lo≤redshift (measuredGraphHeight h x)
  redshiftUpper : ∀ᵐx ∂diskMeasure,redshift (measuredGraphHeight h x)≤hi

theorem actual_fixed_spatial_temporal_bounds {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B) (U : spatialGraphScaledSlopeBound h B):
    ∃lo hi,FixedSpatialTemporalBounds h B lo hi := by
  obtain ⟨m,M,K⟩:=H.uvCubic
  refine ⟨(exp (-m))^2,(exp m)^2,⟨H,B0,sq_pos_of_pos (exp_pos _),sq_pos_of_pos (exp_pos _),U,?_,?_⟩⟩
  · filter_upwards [ae_actual_depth] with x X
    have R:|h x.1 x.2|≤m:=(K x.1 (Ioo_subset_Icc_self X) x.2).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ X.1.le X.2.le) M)
    unfold measuredGraphHeight redshift
    exact pow_le_pow_left₀ (exp_nonneg _) (exp_le_exp.mpr (by linarith only [(abs_le.mp R).2])) 2
  · filter_upwards [ae_actual_depth] with x X
    have R:|h x.1 x.2|≤m:=(K x.1 (Ioo_subset_Icc_self X) x.2).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ X.1.le X.2.le) M)
    unfold measuredGraphHeight redshift
    exact pow_le_pow_left₀ (exp_nonneg _) (exp_le_exp.mpr (by linarith only [(abs_le.mp R).1])) 2

def weakTemporalLossDensity (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  temporalPhysicalLoss x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)

def actualWeakTemporalLoss (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert):ℝ:=
  ∫x,weakTemporalLossDensity h u x ∂diskMeasure

theorem weak_temporal_loss_aemeasurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert):
    AEMeasurable (weakTemporalLossDensity h u) diskMeasure := by
  have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have Z:Measurable (fun s:ℝ=>redshift s):=by unfold redshift;fun_prop
  have R:=H.measuredR
  have A:=H.measuredA
  have U:=weak_unweighted_radial_measurable u
  have V:=weak_unweighted_angular_measurable u
  have K1:AEMeasurable (fun x:ℝ×ℝ=>K x.1 (measuredGraphR h x) (measuredGraphA h x)) diskMeasure:=
    (B.aemeasurable.mul (R.pow_const (2:ℕ))).add ((A.pow_const (2:ℕ)).div B.aemeasurable)
  have K2:AEMeasurable (fun x:ℝ×ℝ=>K x.1 (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=
    (B.aemeasurable.mul (U.pow_const (2:ℕ))).add ((V.pow_const (2:ℕ)).div B.aemeasurable)
  have J:AEMeasurable (fun x:ℝ×ℝ=>minor (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=(R.mul V).sub (A.mul U)
  have α:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)) diskMeasure:=
    Z.comp_aemeasurable H.measuredHeight.aemeasurable
  have C:AEMeasurable (fun x:ℝ×ℝ=>spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x)) diskMeasure:=
    aemeasurable_const.add K1
  have D:AEMeasurable (weakTemporalDeterminant h u) diskMeasure:=
    ((aemeasurable_const.add K1).sub (α.mul K2)).sub (α.mul (J.pow_const (2:ℕ)))
  unfold weakTemporalLossDensity temporalPhysicalLoss
  exact ((continuous_sqrt.measurable.comp_aemeasurable C).sub
    (continuous_sqrt.measurable.comp_aemeasurable D)).div (measurable_fst.aemeasurable.pow_const (2:ℕ))

theorem weak_temporal_K_physical_density_exact (u : DiskEnergyHilbert):
    (fun x=>K x.1 (weakUnweightedR u x) (weakUnweightedA u x)/x.1^2)=ᵐ[diskMeasure]
      actualWeakEnergySquareDensity u := by
  filter_upwards [weak_unweighted_quadratic_exact u,ae_actual_depth] with x X T
  have E:K x.1 (weakUnweightedR u x) (weakUnweightedA u x)/x.1^2=
      2*fullQuad (weakUnweightedR u) (weakUnweightedA u) x:=by
    unfold K fullQuad quadratic radialWeight angularWeight
    field_simp [T.1.ne',(ang_pos T).ne'] <;> ring
  rw [E,X]
  unfold weakJacobiDensity actualWeakEnergySquareDensity
  ring

theorem weak_temporal_loss_nonnegative {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    (V : u∈weakTemporalSpacelikeDomain h):
    0≤ᵐ[diskMeasure] weakTemporalLossDensity h u := by
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at V
  filter_upwards [V,ae_actual_depth] with x X T
  exact temporal_physical_loss_nonneg T _ _ _ _ _ X

theorem actual_weak_temporal_loss_pointwise_upper {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (V : u∈weakTemporalSpacelikeDomain h):
    ∀ᵐx ∂diskMeasure,weakTemporalLossDensity h u x≤hi*sqrt (1+B)*actualWeakEnergySquareDensity u x := by
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at V
  filter_upwards [V,S.scaledBound,S.redshiftUpper,weak_temporal_K_physical_density_exact u,ae_actual_depth] with x V0 U0 A0 K0 X
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let a:=weakUnweightedR u x
  let b:=weakUnweightedA u x
  let z:=measuredGraphHeight h x
  have E:=temporal_physical_loss_upper_energy X z p q a b V0
  change K x.1 p q≤B at U0
  have B1:sqrt (spatialGramFactor x.1 p q)≤sqrt (1+B):=sqrt_le_sqrt (by unfold spatialGramFactor;linarith only [U0])
  have W:=mul_le_mul A0 B1 (sqrt_nonneg _) S.redshiftUpperPos.le
  have E0:=mul_le_mul_of_nonneg_right W (div_nonneg (K_nonneg X a b) (sq_nonneg x.1))
  change K x.1 a b/x.1^2=actualWeakEnergySquareDensity u x at K0
  have Q:=E.trans E0
  rw [K0] at Q
  exact Q

theorem actual_weak_temporal_loss_integrable {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (V : u∈weakTemporalSpacelikeDomain h):
    Integrable (weakTemporalLossDensity h u) diskMeasure := by
  have I:Integrable (fun x=>hi*sqrt (1+B)*actualWeakEnergySquareDensity u x) diskMeasure:=
    (actual_weak_energy_square_density_integrable u).const_mul _
  apply I.mono' (weak_temporal_loss_aemeasurable S.shape u).aestronglyMeasurable
  filter_upwards [actual_weak_temporal_loss_pointwise_upper S V,weak_temporal_loss_nonnegative V] with x X Y
  rw [Real.norm_of_nonneg Y];exact X

theorem actual_weak_temporal_loss_pointwise_lower {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (V : u∈weakTemporalSpacelikeDomain h):
    ∀ᵐx ∂diskMeasure,lo/(2*sqrt (1+B))*actualWeakEnergySquareDensity u x≤weakTemporalLossDensity h u x := by
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at V
  filter_upwards [V,S.scaledBound,S.redshiftLower,weak_temporal_K_physical_density_exact u,ae_actual_depth] with x V0 U0 A0 K0 X
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let a:=weakUnweightedR u x
  let b:=weakUnweightedA u x
  let z:=measuredGraphHeight h x
  have E:=temporal_physical_loss_lower_quadratic X z p q a b V0
  have C:=spatial_gram_factor_pos X p q
  change K x.1 p q≤B at U0
  have B1:sqrt (spatialGramFactor x.1 p q)≤sqrt (1+B):=sqrt_le_sqrt (by unfold spatialGramFactor;linarith only [U0])
  have A1:lo/(2*sqrt (1+B))≤redshift z/(2*sqrt (spatialGramFactor x.1 p q)):=by
    apply le_trans (div_le_div_of_nonneg_left S.redshiftLowerPos.le
      (mul_pos (by norm_num) (sqrt_pos.mpr C)) (mul_le_mul_of_nonneg_left B1 (by norm_num)))
    exact div_le_div_of_nonneg_right A0 (by positivity)
  change K x.1 a b/x.1^2=actualWeakEnergySquareDensity u x at K0
  rw [←K0]
  refine (mul_le_mul_of_nonneg_right A1 (div_nonneg (K_nonneg X a b) (sq_nonneg x.1))).trans ?_
  unfold weakTemporalLossDensity
  convert E using 1 <;> ring

theorem actual_weak_temporal_loss_coercive {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (V : u∈weakTemporalSpacelikeDomain h):
    lo/(2*sqrt (1+B))*‖u‖^2≤actualWeakTemporalLoss h u := by
  rw [←actual_weak_energy_square_density_integral,←integral_const_mul]
  unfold actualWeakTemporalLoss
  exact integral_mono_ae ((actual_weak_energy_square_density_integrable u).const_mul _)
    (actual_weak_temporal_loss_integrable S V) (actual_weak_temporal_loss_pointwise_lower S V)

#print axioms actual_weak_temporal_loss_coercive
end AdS4CFT3.DiskQES.Covariant
