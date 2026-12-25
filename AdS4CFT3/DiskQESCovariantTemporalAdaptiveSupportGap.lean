import AdS4CFT3.DiskQESCovariantTemporalVariationalCharacterization

/-! # Exact inverse-gap-weighted temporal competitor bound

The finite Lorentzian square-root support defect controls an
actual quadratic competitor difference weighted by the optimum's
inverse metric gap 1/√D. Unlike a uniform lower curvature
constant, this records the physical singular stiffness near
the null boundary. The full feasible-direction variational
inequality then gives its true integrability and total
bound by the generalized score gap.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def temporalAdaptiveGapDensity (t h p q a b c d : ℝ):ℝ:=
  redshift h*temporalQuadratic t p q (c-a) (d-b)/(2*t^2*sqrt (determinant t h p q a b))

theorem actual_temporal_directional_support_gap {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0<determinant t h p q a b) (B : 0≤determinant t h p q c d):
    temporalAdaptiveGapDensity t h p q a b c d≤
      temporalPhysicalLoss t h p q c d-temporalPhysicalLoss t h p q a b-
        temporalDirectionalMomentum t h p q a b c d := by
  let x:=determinant t h p q a b
  let y:=determinant t h p q c d
  let z:=temporalBilinear t p q a b (c-a) (d-b)
  let q0:=temporalQuadratic t p q (c-a) (d-b)
  have C:0<sqrt x:=sqrt_pos.mpr A
  have D:y-x= -redshift h*(2*z+q0):=temporal_determinant_difference t h p q a b c d
  have H:=sqrt_temporal_support B A
  change sqrt y-sqrt x≤(y-x)/(2*sqrt x) at H
  rw [D] at H
  have W:=div_le_div_of_nonneg_right H (sq_nonneg t)
  have J: -redshift h*(2*z+q0)/(2*sqrt x)/t^2=
     -redshift h*z/(t^2*sqrt x)-redshift h*q0/(2*t^2*sqrt x):=by ring
  rw [J] at W
  unfold temporalAdaptiveGapDensity temporalPhysicalLoss temporalDirectionalMomentum
  change redshift h*q0/(2*t^2*sqrt x)≤
    (sqrt (spatialGramFactor t p q)-sqrt y)/t^2-(sqrt (spatialGramFactor t p q)-sqrt x)/t^2-
      redshift h*z/(t^2*sqrt x)
  simp only [sub_div] at W ⊢
  simp only [neg_mul,neg_div] at W
  linarith only [W]

def weakTemporalAdaptiveGap (h : ℝ→ℝ→ℝ) (u v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  temporalAdaptiveGapDensity x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x) (weakUnweightedR v x) (weakUnweightedA v x)

theorem weak_temporal_adaptive_gap_aemeasurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert):
    AEMeasurable (weakTemporalAdaptiveGap h u v) diskMeasure := by
  have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have Z:Measurable (fun s:ℝ=>redshift s):=by unfold redshift;fun_prop
  have R:=H.measuredR
  have A:=H.measuredA
  have U:=weak_unweighted_radial_measurable u
  have V:=weak_unweighted_angular_measurable u
  have C: AEMeasurable (fun x=>weakUnweightedR v x-weakUnweightedR u x) diskMeasure:=
    (weak_unweighted_radial_measurable v).sub U
  have D: AEMeasurable (fun x=>weakUnweightedA v x-weakUnweightedA u x) diskMeasure:=
    (weak_unweighted_angular_measurable v).sub V
  have K0:AEMeasurable (fun x=>minor (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR v x-weakUnweightedR u x)
      (weakUnweightedA v x-weakUnweightedA u x)) diskMeasure:=(R.mul D).sub (A.mul C)
  have E:AEMeasurable (fun x=>temporalQuadratic x.1 (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR v x-weakUnweightedR u x) (weakUnweightedA v x-weakUnweightedA u x)) diskMeasure:=
    ((B.aemeasurable.mul (C.pow_const (2:ℕ))).add ((D.pow_const (2:ℕ)).div B.aemeasurable)).add (K0.pow_const (2:ℕ))
  have α:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)) diskMeasure:=Z.comp_aemeasurable H.measuredHeight.aemeasurable
  unfold weakTemporalAdaptiveGap temporalAdaptiveGapDensity
  exact (α.mul E).div ((aemeasurable_const.mul (measurable_fst.aemeasurable.pow_const (2:ℕ))).mul
    (continuous_sqrt.measurable.comp_aemeasurable (weak_temporal_determinant_aemeasurable H u)))

theorem actual_fixed_spatial_temporal_optimal_adaptive_gap {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u v : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (V : v∈periodicTemporalDomain S.shape P)
    (M : ∀w∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps w):
    Integrable (weakTemporalAdaptiveGap h u.1 v.1) diskMeasure ∧
      (∫x,weakTemporalAdaptiveGap h u.1 v.1 x ∂diskMeasure)≤
        actualWeakTemporalNegativeScore S.shape P F eps v-actualWeakTemporalNegativeScore S.shape P F eps u := by
  obtain ⟨D,N⟩:=(actual_fixed_spatial_temporal_maximum_iff_feasible_momentum S P F eps u U).mp M
  obtain ⟨I,K⟩:=N v V
  have V0:∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v.1 x:=V
  have N0:0≤ᵐ[diskMeasure] weakTemporalAdaptiveGap h u.1 v.1:=by
    filter_upwards [ae_actual_depth] with x T
    unfold weakTemporalAdaptiveGap temporalAdaptiveGapDensity
    exact div_nonneg (mul_nonneg (temporal_redshift_positive _).le (temporal_quadratic_nonneg T _ _ _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sqrt_nonneg _))
  have H:∀ᵐx ∂diskMeasure,weakTemporalAdaptiveGap h u.1 v.1 x≤weakTemporalLossDensity h v.1 x-
      weakTemporalLossDensity h u.1 x-weakTemporalDirectionalMomentum h u.1 v.1 x:=by
    filter_upwards [D,V0,ae_actual_depth] with x X Y T
    exact actual_temporal_directional_support_gap T _ _ _ _ _ _ _ X Y
  have I0:=actual_weak_temporal_loss_integrable S U
  have I1:=actual_weak_temporal_loss_integrable S V
  have J:Integrable (fun x=>weakTemporalLossDensity h v.1 x-weakTemporalLossDensity h u.1 x-
      weakTemporalDirectionalMomentum h u.1 v.1 x) diskMeasure:=(I1.sub I0).sub I
  have G:Integrable (weakTemporalAdaptiveGap h u.1 v.1) diskMeasure:=by
    apply J.mono' (weak_temporal_adaptive_gap_aemeasurable S.shape u.1 v.1).aestronglyMeasurable
    filter_upwards [N0,H] with x X Y
    rw [Real.norm_of_nonneg X]
    exact Y
  have L:=integral_mono_ae G J H
  have I10:Integrable (fun x=>weakTemporalLossDensity h v.1 x-weakTemporalLossDensity h u.1 x) diskMeasure:=I1.sub I0
  rw [integral_sub I10 I,integral_sub I1 I0] at L
  change (∫x,weakTemporalAdaptiveGap h u.1 v.1 x ∂diskMeasure)≤actualWeakTemporalLoss h v.1-
    actualWeakTemporalLoss h u.1-(∫x,weakTemporalDirectionalMomentum h u.1 v.1 x ∂diskMeasure) at L
  rw [map_sub,inner_sub_right] at K
  unfold actualWeakTemporalNegativeScore
  exact ⟨G,by linarith only [L,K]⟩

#print axioms actual_fixed_spatial_temporal_optimal_adaptive_gap
end AdS4CFT3.DiskQES.Covariant
