import AdS4CFT3.DiskQESAngularExactPrimalStateEntropyEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual first derivative of on-shell affine QES entropy along a supplied state line
Suppose the actual physical exact QES exists at the
base state and in a neighborhood along F+sG, with
each actual solution satisfying the unit scaled-slope
bound. The exact entropy-envelope estimate gives
a quadratic remainder ≤(3ε/2)s²‖G‖² from first-order
height work s⟨G,H u(0)⟩. Hence the genuine on-shell
generalized entropy is differentiable at zero with
that precise state force derivative. No derivative
of the optimizing graph is postulated; neighboring
actual attainment and slope estimates are explicit
state-specific physical premises.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAffineQESStateLineEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    (u : ℝ→periodicPhysicalClosure H P) (s : ℝ):ℝ:=
  actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (physicalAffineStateLine F G s)) (u s) eps

theorem actual_affine_qes_state_line_remainder {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : ℝ→periodicPhysicalClosure H P) (s : ℝ)
    (Q0 : exactPeriodicQESResidual H P (u 0) F eps=0)
    (Q : exactPeriodicQESResidual H P (u s) (physicalAffineStateLine F G s) eps=0)
    (U0 : ∀ᵐx ∂diskMeasure,x.1^2*(((u 0).1 0 x)^2+((u 0).1 1 x)^2)≤1)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*(((u s).1 0 x)^2+((u s).1 1 x)^2)≤1):
    |actualAffineQESStateLineEntropy H P F G eps u s-actualAffineQESStateLineEntropy H P F G eps u 0-
      s*inner ℝ G (periodicHeightOperator H P (u 0))|≤(3*eps/2)*s^2*‖G‖^2 := by
  have A:=actual_exact_qes_affine_state_envelope_remainder H P F (physicalAffineStateLine F G s) E
    (u 0) (u s) Q0 Q U0 U
  have B:physicalAffineStateLine F G s-F=s • G:=by unfold physicalAffineStateLine;module
  unfold actualAffineEnvelopeDefect at A
  rw [B,real_inner_smul_left G (periodicHeightOperator H P (u 0)) s,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at A
  unfold actualAffineQESStateLineEntropy
  have C:physicalAffineStateLine F G 0=F:=by unfold physicalAffineStateLine;rw [zero_smul,add_zero]
  rw [C]
  exact A.trans_eq (by ring)

theorem actual_affine_qes_state_line_hasDerivAt {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : ℝ→periodicPhysicalClosure H P)
    (Q0 : exactPeriodicQESResidual H P (u 0) F eps=0)
    (U0 : ∀ᵐx ∂diskMeasure,x.1^2*(((u 0).1 0 x)^2+((u 0).1 1 x)^2)≤1)
    (A : ∀ᶠs:ℝ in 𝓝 0,exactPeriodicQESResidual H P (u s) (physicalAffineStateLine F G s) eps=0 ∧
      ∀ᵐx ∂diskMeasure,x.1^2*(((u s).1 0 x)^2+((u s).1 1 x)^2)≤1):
    HasDerivAt (actualAffineQESStateLineEntropy H P F G eps u) (inner ℝ G (periodicHeightOperator H P (u 0))) 0 := by
  let f:=actualAffineQESStateLineEntropy H P F G eps u
  let d:=inner ℝ G (periodicHeightOperator H P (u 0))
  let K:ℝ:=(3*eps/2)*‖G‖^2
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  simp only [zero_add]
  have B:Tendsto (fun s:ℝ=>K*|s|) (𝓝[≠] 0) (𝓝 (0:ℝ)):=by
    have C:Tendsto (fun s:ℝ=>|s|) (𝓝[≠] 0) (𝓝 0):=by
      simpa only [abs_zero] using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using C.const_mul K
  apply squeeze_zero' (Eventually.of_forall fun s=>norm_nonneg _) _ B
  have A0:∀ᶠs:ℝ in 𝓝[≠] 0,exactPeriodicQESResidual H P (u s) (physicalAffineStateLine F G s) eps=0 ∧
      ∀ᵐx ∂diskMeasure,x.1^2*(((u s).1 0 x)^2+((u s).1 1 x)^2)≤1:=A.filter_mono nhdsWithin_le_nhds
  filter_upwards [A0,self_mem_nhdsWithin] with s S X
  have N:s≠0:=X
  have R:=actual_affine_qes_state_line_remainder H P F G E u s Q0 S.1 U0 S.2
  change ‖s⁻¹ • (f s-f 0)-d‖≤K*|s|
  rw [smul_eq_mul,show s⁻¹*(f s-f 0)-d=(f s-f 0-s*d)/s by field_simp [N] <;>ring,Real.norm_eq_abs,abs_div]
  have P:|f s-f 0-s*d|≤K*s^2:=R.trans_eq (by unfold K;ring)
  exact (div_le_div_of_nonneg_right P (abs_nonneg s)).trans_eq (by
    rw [←sq_abs s]
    field_simp [(abs_pos.mpr N).ne'] <;> ring)

#print axioms actual_affine_qes_state_line_hasDerivAt
end AdS4CFT3.DiskQES.Angular
