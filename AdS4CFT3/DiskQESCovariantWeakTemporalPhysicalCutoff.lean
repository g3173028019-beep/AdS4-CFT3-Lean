import AdS4CFT3.DiskQESCovariantTemporalMaximumPositiveGap
import AdS4CFT3.DiskQESCovariantTemporalRelativeCutoff

/-! # Actual weak temporal graph relative entropy with the physical-z regulator

The completed weak temporal gradient's genuine measured determinant
defines regulated covariant area on the same physical retained set as
its fixed spatial graph. Subtraction and removal of the true physical-z
regulator give the exact finite weak loss. No smooth representative of
the temporal derivatives is assumed or asserted. In particular the
unique weak maximum really maximizes the resulting finite relative
area plus the supplied affine state work.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def weakTemporalCovariantAreaDensity (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  sqrt (weakTemporalDeterminant h u x)/x.1^2

def weakTemporalCovariantCutArea (p : ℝ) (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert):ℝ:=
  ∫x in fullRetained p (measuredGraphHeight h),weakTemporalCovariantAreaDensity h u x ∂diskMeasure

theorem weak_temporal_area_loss_split (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):
    weakTemporalCovariantAreaDensity h u x=
      density x.1 (measuredGraphR h x) (measuredGraphA h x)-weakTemporalLossDensity h u x := by
  unfold weakTemporalCovariantAreaDensity weakTemporalLossDensity weakTemporalDeterminant temporalPhysicalLoss
    spatialGramFactor density gramRoot
  ring

theorem actual_fixed_spatial_weak_cut_area_split {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) {p : ℝ} (P : 0<p):
    weakTemporalCovariantCutArea p h u=
      fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)-
      ∫x in fullRetained p (measuredGraphHeight h),weakTemporalLossDensity h u x ∂diskMeasure := by
  let H:=S.shape
  have L:=actual_weak_temporal_loss_integrable S U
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
  have S_1:IntegrableOn (fun x:ℝ×ℝ=>density x.1 (measuredGraphR h x) (measuredGraphA h x))
      (fullRetained p (measuredGraphHeight h)) diskMeasure:=by
    apply (AI.add D).congr
    exact ae_of_all _ fun x=>by
      change 1/x.1^2+subDensity x.1 (measuredGraphR h x) (measuredGraphA h x)=
        density x.1 (measuredGraphR h x) (measuredGraphA h x)
      simp only [subDensity,density,base_root]
      ring
  unfold weakTemporalCovariantCutArea fullPhysicalArea
  simp_rw [weak_temporal_area_loss_split]
  exact integral_sub S_1 L.integrableOn

theorem actual_weak_temporal_own_cut_loss_limit {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h):
    Tendsto (fun p=>∫x in fullRetained p (measuredGraphHeight h),weakTemporalLossDensity h u x ∂diskMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (actualWeakTemporalLoss h u)) := by
  let H:=S.shape
  let f:=weakTemporalLossDensity h u
  have I:=actual_weak_temporal_loss_integrable S U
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

theorem actual_fixed_spatial_weak_temporal_physical_cutoff {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h):
    Tendsto (fun p=>weakTemporalCovariantCutArea p h u-
      fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h))
      (𝓝[>] (0:ℝ)) (𝓝 (-actualWeakTemporalLoss h u)) := by
  have L:=(actual_weak_temporal_own_cut_loss_limit S U).neg
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  rw [actual_fixed_spatial_weak_cut_area_split S U P]
  ring

#print axioms actual_fixed_spatial_weak_temporal_physical_cutoff
end AdS4CFT3.DiskQES.Covariant
