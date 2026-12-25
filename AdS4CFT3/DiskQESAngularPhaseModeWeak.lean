import AdS4CFT3.DiskQESAngularPhaseModeProjection
import AdS4CFT3.DiskQESAngularNonnegativeModeWeak

/-!
# Actual phase-resolved weak Green cancellation

The literal full-disk phase cross term is integrable by the
true phase-mode finite energy. The actual affine source pair
is integrable by continuity and compact source support.
The two phase pairings have exactly the same relative-phase
factor, allowing the actual nonnegative-frequency radial
weak Green identity to cancel them jointly for any input
and output phases.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance phaseWeakFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem phase_modal_cross_integrable {n m : ℕ} {j f u v : ℝ→ℝ}
    (L : MixedPhysicalModeResponse n j u) (S : MixedPhysicalModeResponse m f v) (α β : ℝ):
    Integrable (phaseMeasuredCross n m α β u v) diskMeasure := by
  obtain ⟨A,B⟩:=phase_mode_measurable L α
  obtain ⟨C,D⟩:=phase_mode_measurable S β
  exact full_cross_integrable A.aemeasurable B.aemeasurable C.aemeasurable D.aemeasurable
    (phase_mode_measured_energy L α) (phase_mode_measured_energy S β)

theorem phase_modal_source_integrable (n m : ℕ) (α β : ℝ) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    Integrable (phaseSourcePair n m α β j v) diskMeasure := by
  obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨E,HE⟩:=isCompact_Icc.exists_bound_of_continuousOn S.heightCont
  have A:=J.continuous.measurable
  have B:=S.heightMeasured
  have M:Measurable (phaseSourcePair n m α β j v):=by
    unfold phaseSourcePair;fun_prop
  apply (integrable_const (|D| * |E|)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have D1:‖j x.1‖≤|D|:=(HD _ T).trans (le_abs_self _)
  have E1:‖v x.1‖≤|E|:=(HE _ T).trans (le_abs_self _)
  have A1:‖cos ((n:ℝ)*x.2+α)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have B1:‖cos ((m:ℝ)*x.2+β)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  unfold phaseSourcePair
  rw [norm_mul,norm_mul,norm_mul]
  have X1:‖j x.1‖*‖cos ((n:ℝ)*x.2+α)‖≤|D|:=
    (mul_le_mul D1 A1 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  have X2:‖v x.1‖*‖cos ((m:ℝ)*x.2+β)‖≤|E|:=
    (mul_le_mul E1 B1 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  calc
    _=(‖j x.1‖*‖cos ((n:ℝ)*x.2+α)‖)*(‖v x.1‖*‖cos ((m:ℝ)*x.2+β)‖):=by ring
    _≤|D| * |E|:=mul_le_mul X1 X2 (by positivity) (abs_nonneg _)

theorem phase_mode_weak_cancellation (n : ℕ) {m : ℕ} (α β : ℝ) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    (∫x,phaseMeasuredCross n m α β (nonnegativeLeadingResponse n j) v x ∂diskMeasure)+
      (∫x,phaseSourcePair n m α β j v x ∂diskMeasure)=0 := by
  have L:=(actual_nonnegative_leading_mode n J).physical
  have I:=phase_modal_cross_integrable L S α β
  have K:=physical_modal_cross_integrable L S
  have A:=phase_modal_source_integrable n m α β J S
  have B:=incoming_modal_source_pair_integrable n m J S
  rw [phase_cross_disk_rescale n m α β _ v I K,phase_source_disk_rescale n m α β j v A B,
    ←mul_add,nonnegative_mode_weak_cancellation n J S,mul_zero]

#print axioms phase_mode_weak_cancellation
end AdS4CFT3.DiskQES.Angular
