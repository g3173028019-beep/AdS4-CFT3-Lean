import AdS4CFT3.DiskQESCovariantWeakTemporalLoss
import AdS4CFT3.DiskQESCovariantTemporalSpacelikeScaleGain

/-! # Actual weak temporal scale feasibility and null gain

The genuine physical weighted Hilbert components scale in the measured
chart, so the exact determinant scaling identity and pointwise loss
gain apply to the complete weak spacelike domain. A movement toward
the zero temporal normal is feasible and always reduces relative
area loss. On any actual null-saturated chart set, the loss reduction
dominates the square root of the variation parameter.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem weak_temporal_determinant_aemeasurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert):
    AEMeasurable (weakTemporalDeterminant h u) diskMeasure := by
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
  exact ((aemeasurable_const.add K1).sub (α.mul K2)).sub (α.mul (J.pow_const (2:ℕ)))

theorem weak_temporal_unweighted_scale (s : ℝ) (u : DiskEnergyHilbert):
    weakUnweightedR (s • u)=ᵐ[diskMeasure] (fun x=>s*weakUnweightedR u x) ∧
    weakUnweightedA (s • u)=ᵐ[diskMeasure] fun x=>s*weakUnweightedA u x := by
  constructor
  · filter_upwards [Lp.coeFn_smul s (u 0)] with x E
    unfold weakUnweightedR
    change ((s • u 0:DiskGradientL2) x)/sqrt (radialWeight x.1)=_
    rw [E,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  · filter_upwards [Lp.coeFn_smul s (u 1)] with x E
    unfold weakUnweightedA
    change ((s • u 1:DiskGradientL2) x)/sqrt (angularWeight x.1)=_
    rw [E,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

theorem weak_temporal_scaled_feasible {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    (1-s) • u∈weakTemporalSpacelikeDomain h := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_scale (1-s) u
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h ((1-s) • u) x
  filter_upwards [U,R,A,ae_actual_depth] with x U0 X Y T
  unfold weakTemporalDeterminant at U0 ⊢
  rw [X,Y]
  exact U0.trans (temporal_scaled_determinant_increases T _ _ _ _ _ S0 S1)

theorem weak_temporal_scale_loss_gain {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {s : ℝ}
    (S0 : 0≤s) (S1 : s≤1):
    ∀ᵐx ∂diskMeasure,
      0≤weakTemporalLossDensity h u x-weakTemporalLossDensity h ((1-s) • u) x ∧
      (weakTemporalDeterminant h u x=0→
        sqrt s≤weakTemporalLossDensity h u x-weakTemporalLossDensity h ((1-s) • u) x) := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_scale (1-s) u
  filter_upwards [R,A,ae_actual_depth] with x X Y T
  unfold weakTemporalLossDensity weakTemporalDeterminant
  rw [X,Y]
  exact ⟨sub_nonneg.mpr (temporal_scaled_loss_decreases T _ _ _ _ _ S0 S1),
    fun N=>temporal_scaled_null_loss_gain T _ _ _ _ _ S0 S1 N⟩

#print axioms weak_temporal_scale_loss_gain
end AdS4CFT3.DiskQES.Covariant
