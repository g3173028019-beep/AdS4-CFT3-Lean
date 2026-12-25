import AdS4CFT3.DiskQESCovariantTemporalMeasuredLoss
import AdS4CFT3.DiskQESNonradialPhysicalCutoffCore

/-! # True fixed-spatial relative covariant area at the physical-z cutoff

Both the static and temporal-normal deformed graphs have the same
actual spatial height, hence the same true retained set
z=R t exp(h)≥δ. Their finite regulated area difference equals
minus the integrated exact temporal Gram loss on that retained set.
The loss is integrable under actual finite temporal energy and
bounded scaled spatial slope. Dominated convergence removes the
physical regulator directly, retaining the full nonlinear minor.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def measuredTemporalCovariantAreaDensity (h τ : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  temporalFixedSpatialAreaDensity x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (measuredGraphR τ x) (measuredGraphA τ x)

def measuredTemporalCovariantCutArea (p : ℝ) (h τ : ℝ→ℝ→ℝ):ℝ:=
  ∫x in fullRetained p (measuredGraphHeight h),measuredTemporalCovariantAreaDensity h τ x ∂diskMeasure

theorem measured_temporal_area_loss_split (h τ : ℝ→ℝ→ℝ) (x : ℝ×ℝ):
    measuredTemporalCovariantAreaDensity h τ x=
      density x.1 (measuredGraphR h x) (measuredGraphA h x)-measuredTemporalPhysicalLoss h τ x := by
  unfold measuredTemporalCovariantAreaDensity temporalFixedSpatialAreaDensity measuredTemporalPhysicalLoss
    temporalPhysicalLoss spatialGramFactor density gramRoot
  ring

theorem actual_temporal_covariant_cut_area_split {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (T : PhysicalFiniteGraph τ) {B : ℝ} (B0 : 0≤B)
    (U : spatialGraphScaledSlopeBound h B) (V : temporalGraphSpacelike h τ) {p : ℝ} (P : 0<p):
    measuredTemporalCovariantCutArea p h τ=
      fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)-
      ∫x in fullRetained p (measuredGraphHeight h),measuredTemporalPhysicalLoss h τ x ∂diskMeasure := by
  have L:=actual_measured_temporal_loss_integrable H T B0 U V
  obtain ⟨m,M,K⟩:=H.uvCubic
  have W:∀φ,∀t∈Ioo (0:ℝ) 1,exp (-m)≤exp (-measuredGraphHeight h (t,φ)):=by
    intro φ t T
    have A:|h t φ|≤m:=(K t (Ioo_subset_Icc_self T) φ).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le) M)
    change exp (-m)≤exp (-(h t φ))
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp A).2])
  have A:=vacuum_cut_integrable P (exp_pos (-m)) H.measuredHeight W
  have AI:IntegrableOn (fun x:ℝ×ℝ=>1/x.1^2) (fullRetained p (measuredGraphHeight h)) diskMeasure :=
    (integrable_indicator_iff (full_retained_measurable p H.measuredHeight)).mp A
  have D:IntegrableOn (fun x:ℝ×ℝ=>subDensity x.1 (measuredGraphR h x) (measuredGraphA h x))
      (fullRetained p (measuredGraphHeight h)) diskMeasure:=by
    simpa only [one_mul] using (exact_full_area_integrable H.finiteQuad 1).integrableOn (s:=fullRetained p (measuredGraphHeight h))
  have S:IntegrableOn (fun x:ℝ×ℝ=>density x.1 (measuredGraphR h x) (measuredGraphA h x))
      (fullRetained p (measuredGraphHeight h)) diskMeasure:=by
    apply (AI.add D).congr
    exact ae_of_all _ fun x=>by
      change 1/x.1^2+subDensity x.1 (measuredGraphR h x) (measuredGraphA h x)=
        density x.1 (measuredGraphR h x) (measuredGraphA h x)
      simp only [subDensity,density,base_root]
      ring
  unfold measuredTemporalCovariantCutArea fullPhysicalArea
  simp_rw [measured_temporal_area_loss_split]
  exact integral_sub S L.integrableOn

theorem actual_temporal_own_cut_loss_limit {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (T : PhysicalFiniteGraph τ) {B : ℝ} (B0 : 0≤B)
    (U : spatialGraphScaledSlopeBound h B) (V : temporalGraphSpacelike h τ):
    Tendsto (fun p=>∫x in fullRetained p (measuredGraphHeight h),measuredTemporalPhysicalLoss h τ x ∂diskMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (∫x,measuredTemporalPhysicalLoss h τ x ∂diskMeasure)) := by
  let f:=measuredTemporalPhysicalLoss h τ
  have I:=actual_measured_temporal_loss_integrable H T B0 U V
  have L:Tendsto (fun p=>∫x,(fullRetained p (measuredGraphHeight h)).indicator f x ∂diskMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (∫x,f x ∂diskMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=fun p=>(fullRetained p (measuredGraphHeight h)).indicator f)
      (fun x=>‖f x‖)
    · exact Eventually.of_forall fun p=>I.aestronglyMeasurable.indicator (full_retained_measurable p H.measuredHeight)
    · exact Eventually.of_forall fun p=>ae_of_all _ fun x=>by
        by_cases X:x∈fullRetained p (measuredGraphHeight h) <;>simp [X,norm_nonneg]
    · exact I.norm
    · filter_upwards [ae_actual_depth] with x X
      apply tendsto_const_nhds.congr'
      have M:0<exp (-measuredGraphHeight h x):=exp_pos _
      filter_upwards [Ioo_mem_nhdsGT (div_pos X.1 M)] with p P
      have Y:x∈fullRetained p (measuredGraphHeight h):=(lt_div_iff₀ M).mp P.2 |>.le
      simp [Y]
  apply L.congr
  intro p
  exact integral_indicator (full_retained_measurable p H.measuredHeight)

theorem actual_temporal_relative_physical_cutoff_limit {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (T : PhysicalFiniteGraph τ) {B : ℝ} (B0 : 0≤B)
    (U : spatialGraphScaledSlopeBound h B) (V : temporalGraphSpacelike h τ):
    Tendsto (fun p=>measuredTemporalCovariantCutArea p h τ-
      fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h))
      (𝓝[>] (0:ℝ)) (𝓝 (-∫x,measuredTemporalPhysicalLoss h τ x ∂diskMeasure)) := by
  have L:=(actual_temporal_own_cut_loss_limit H T B0 U V).neg
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  rw [actual_temporal_covariant_cut_area_split H T B0 U V P]
  ring

#print axioms actual_temporal_relative_physical_cutoff_limit
end AdS4CFT3.DiskQES.Covariant
