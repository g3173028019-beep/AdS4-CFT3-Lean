import AdS4CFT3.DiskQESAngularAllModeCrossProjection
import AdS4CFT3.DiskQESAngularMixedPhysicalResponse

/-!
# Actual weak cancellation of an incoming mode against any output mode

The genuine leading compact-interior ordinary Green response
pairs with an arbitrary physical output response, including
zero and dipole. Unmatched frequencies vanish by full-circle
orthogonality. Matched modes have the actual radial weak Jacobi
identity: their true finite measured cross energy supplies
the radial integrability via Fubini, and the actual UV cubic
trace and continuous finite endpoint height make boundary work
vanish. Thus every ordered leading/test modal pair obeys the
desired physical affine-force cancellation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance modalWeakFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem physical_mode_height_rim {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u):
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,C0,H⟩:=S.uvCubic
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=(X.pow 3).const_mul C;rw [zero_pow (by decide),mul_zero] at A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ A
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [Real.norm_eq_abs];exact H t (Ioo_subset_Icc_self T)

theorem physical_mode_measured_jets {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u):
    Measurable (harmonicJetR q (deriv u)) ∧ Measurable (harmonicJetA q u) := by
  have A:=measurable_deriv u
  have B:=S.heightMeasured
  constructor
  · unfold harmonicJetR wave;fun_prop
  · unfold harmonicJetA waveFlux wave;fun_prop

theorem incoming_modal_source_pair_integrable (n m : ℕ) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    Integrable (modalSourcePair n m j v) diskMeasure := by
  obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨E,HE⟩:=isCompact_Icc.exists_bound_of_continuousOn S.heightCont
  have A:=J.continuous.measurable
  have B:=S.heightMeasured
  have M:Measurable (modalSourcePair n m j v):=by
    unfold modalSourcePair
    exact (((A.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))).mul
      (B.comp measurable_fst)).mul (measurable_cos.comp (measurable_const.mul measurable_snd))
  apply (integrable_const (|D| * |E|)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have D1:‖j x.1‖≤|D|:=(HD _ T).trans (le_abs_self _)
  have E1:‖v x.1‖≤|E|:=(HE _ T).trans (le_abs_self _)
  have A1:‖cos ((n:ℝ)*x.2)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have B1:‖cos ((m:ℝ)*x.2)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  unfold modalSourcePair
  rw [norm_mul,norm_mul,norm_mul]
  have X1:‖j x.1‖*‖cos ((n:ℝ)*x.2)‖≤|D|:=
    (mul_le_mul D1 A1 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  have X2:‖v x.1‖*‖cos ((m:ℝ)*x.2)‖≤|E|:=
    (mul_le_mul E1 B1 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  calc
    _=(‖j x.1‖*‖cos ((n:ℝ)*x.2)‖)*(‖v x.1‖*‖cos ((m:ℝ)*x.2)‖):=by ring
    _≤|D| * |E|:=mul_le_mul X1 X2 (by positivity) (abs_nonneg _)

theorem incoming_modal_cross_integrable {n m : ℕ} (N : 1<n) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    Integrable (modalMeasuredCross n m (response n j) v) diskMeasure := by
  have N1:1<(n:ℝ):=by exact_mod_cast N
  obtain ⟨A,B⟩:=physical_mode_measured_jets S
  have I:=(response_measured_quad_quartic N1 J).1
  exact full_cross_integrable (harmonic_radial_ae_measurable n J)
    (harmonic_angular_measurable n J).aemeasurable A.aemeasurable B.aemeasurable I S.finiteEnergy

theorem actual_modal_pair_weak_cancellation {n m : ℕ} (N : 1<n) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    (∫x,modalMeasuredCross n m (response n j) v x ∂diskMeasure)+
      (∫x,modalSourcePair n m j v x ∂diskMeasure)=0 := by
  have N0:0<n:=by omega
  have N1:1<(n:ℝ):=by exact_mod_cast N
  have I:=incoming_modal_cross_integrable N J S
  have C:=incoming_modal_source_pair_integrable n m J S
  by_cases E:n=m
  · subst m
    have R:=modal_cross_matched_integrable N0 j v I
    have Q:IntervalIntegrable (fun t=>j t*v t) volume 0 1:=
      (J.continuous.continuousOn.mul S.heightCont).intervalIntegrable_of_Icc zero_le_one
    rw [modal_cross_matched N0 j v I,modal_source_matched N0 j v C,←mul_add,
      weak_response_source N1 J (fun t T=>(S.equation.jets t T).1) (physical_mode_height_rim S)
        (endpoint_closed_axis_limit S.heightCont) R Q,mul_zero]
  · rw [modal_cross_zero_unmatched N0 E (response n j) v I,modal_source_zero_unmatched N0 E j v C,zero_add]

#print axioms actual_modal_pair_weak_cancellation
end AdS4CFT3.DiskQES.Angular
