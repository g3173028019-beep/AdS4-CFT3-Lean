import AdS4CFT3.DiskQESCovariantTemporalPhysicalLoss
import AdS4CFT3.DiskQESAngularFinitePhysicalGraph

/-! # Genuine measured relative temporal loss in the physical disk energy space

For a fixed spatial physical graph of bounded scaled spatial slope,
its actual cubic trace bounds the redshift uniformly on the disk.
The exact temporal Gram loss is dominated by a finite constant
times the original true weighted temporal quadratic energy.
Thus every actual spacelike finite-energy temporal graph has
a finite relative Lorentzian area loss. The result retains the
mixed spatial-temporal minor and does not replace the exact
Lorentzian area by its quadratic normal-mode approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def measuredTemporalPhysicalLoss (h τ : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  temporalPhysicalLoss x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (measuredGraphR τ x) (measuredGraphA τ x)

def temporalGraphSpacelike (h τ : ℝ→ℝ→ℝ):Prop:=
  ∀ᵐx ∂diskMeasure,0≤determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (measuredGraphR τ x) (measuredGraphA τ x)

def spatialGraphScaledSlopeBound (h : ℝ→ℝ→ℝ) (B : ℝ):Prop:=
  ∀ᵐx ∂diskMeasure,K x.1 (measuredGraphR h x) (measuredGraphA h x)≤B

theorem measured_temporal_physical_loss_aemeasurable {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (T : PhysicalFiniteGraph τ):
    AEMeasurable (measuredTemporalPhysicalLoss h τ) diskMeasure := by
  have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have Z:Measurable (fun s:ℝ=>redshift s):=by unfold redshift;fun_prop
  have R:=H.measuredR
  have A:=H.measuredA
  have U:=T.measuredR
  have V:=T.measuredA
  have K1:AEMeasurable (fun x:ℝ×ℝ=>K x.1 (measuredGraphR h x) (measuredGraphA h x)) diskMeasure:=
    (B.aemeasurable.mul (R.pow_const (2:ℕ))).add ((A.pow_const (2:ℕ)).div B.aemeasurable)
  have K2:AEMeasurable (fun x:ℝ×ℝ=>K x.1 (measuredGraphR τ x) (measuredGraphA τ x)) diskMeasure:=
    (B.aemeasurable.mul (U.pow_const (2:ℕ))).add ((V.pow_const (2:ℕ)).div B.aemeasurable)
  have J:AEMeasurable (fun x:ℝ×ℝ=>minor (measuredGraphR h x) (measuredGraphA h x)
      (measuredGraphR τ x) (measuredGraphA τ x)) diskMeasure:=(R.mul V).sub (A.mul U)
  have α:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)) diskMeasure:=
    Z.comp_aemeasurable H.measuredHeight.aemeasurable
  have C:AEMeasurable (fun x:ℝ×ℝ=>spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x)) diskMeasure:=
    aemeasurable_const.add K1
  have D:AEMeasurable (fun x:ℝ×ℝ=>determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x)
      (measuredGraphA h x) (measuredGraphR τ x) (measuredGraphA τ x)) diskMeasure:=
    ((aemeasurable_const.add K1).sub (α.mul K2)).sub (α.mul (J.pow_const (2:ℕ)))
  unfold measuredTemporalPhysicalLoss temporalPhysicalLoss
  exact ((continuous_sqrt.measurable.comp_aemeasurable C).sub
    (continuous_sqrt.measurable.comp_aemeasurable D)).div (measurable_fst.aemeasurable.pow_const (2:ℕ))

theorem actual_temporal_spacelike_loss_nonneg {h τ : ℝ→ℝ→ℝ}
    (V : temporalGraphSpacelike h τ):
    0≤ᵐ[diskMeasure] measuredTemporalPhysicalLoss h τ := by
  filter_upwards [V,ae_actual_depth] with x X T
  exact temporal_physical_loss_nonneg T _ _ _ _ _ X

theorem actual_spatial_cubic_graph_uniform_redshift_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h):
    ∃m>0,∀ᵐx ∂diskMeasure,redshift (measuredGraphHeight h x)≤m := by
  obtain ⟨m,M,B⟩:=H.uvCubic
  refine ⟨(exp m)^2,sq_pos_of_pos (exp_pos _),?_⟩
  filter_upwards [ae_actual_depth] with x T
  have E:|h x.1 x.2|≤m:=(B x.1 (Ioo_subset_Icc_self T) x.2).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le) M)
  unfold redshift measuredGraphHeight
  exact pow_le_pow_left₀ (exp_nonneg _) (exp_le_exp.mpr (by linarith only [(abs_le.mp E).1])) 2

theorem actual_measured_temporal_loss_integrable {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (T : PhysicalFiniteGraph τ) {B : ℝ} (B0 : 0≤B)
    (U : spatialGraphScaledSlopeBound h B) (V : temporalGraphSpacelike h τ):
    Integrable (measuredTemporalPhysicalLoss h τ) diskMeasure := by
  obtain ⟨m,M,J⟩:=actual_spatial_cubic_graph_uniform_redshift_bound H
  have I:=T.finiteQuad.const_mul (2*m*sqrt (1+B))
  apply I.mono' (measured_temporal_physical_loss_aemeasurable H T).aestronglyMeasurable
  filter_upwards [J,U,V,ae_actual_depth] with x J0 U0 V0 X
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let a:=measuredGraphR τ x
  let b:=measuredGraphA τ x
  let z:=measuredGraphHeight h x
  have E:=temporal_physical_loss_upper_energy X z p q a b V0
  have K0:0≤K x.1 a b:=K_nonneg X _ _
  have C0:0≤spatialGramFactor x.1 p q:=(spatial_gram_factor_pos X p q).le
  have B1:sqrt (spatialGramFactor x.1 p q)≤sqrt (1+B):=sqrt_le_sqrt (by unfold spatialGramFactor;linarith only [U0])
  have A0:0≤redshift z:=(temporal_redshift_positive z).le
  have Q0:0≤K x.1 a b/x.1^2:=div_nonneg K0 (sq_nonneg _)
  have E1:redshift z*sqrt (spatialGramFactor x.1 p q)≤m*sqrt (1+B):=
    mul_le_mul J0 B1 (sqrt_nonneg _) M.le
  have E2:=mul_le_mul_of_nonneg_right E1 Q0
  have K1:K x.1 a b/x.1^2=2*fullQuad (measuredGraphR τ) (measuredGraphA τ) x:=by
    unfold K fullQuad quadratic radialWeight angularWeight a b
    field_simp [X.1.ne',(ang_pos X).ne'] <;> ring
  have R:=E.trans E2
  rw [K1] at R
  unfold measuredTemporalPhysicalLoss
  rw [Real.norm_of_nonneg (temporal_physical_loss_nonneg X z p q a b V0)]
  exact R.trans_eq (by ring)

#print axioms actual_measured_temporal_loss_integrable
end AdS4CFT3.DiskQES.Covariant
