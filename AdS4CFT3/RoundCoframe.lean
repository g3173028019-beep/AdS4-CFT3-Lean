import AdS4CFT3.RoundExterior
import AdS4CFT3.QuaternionModes
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! # Reconstructing actual one-forms from their S³ orthonormal frame components
The ambient extensions divide by |q|², so their components are the prescribed
fields on a neighborhood of every point with |q|=1. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Quaternion ContinuousAlternatingMap Filter
open scoped Quaternion Topology
abbrev FormFiber := H [⋀^Fin 1]→L[ℝ] ℂ
def metricCovector (i : Fin 3) : H →L[ℝ] FormFiber :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=H) (F:=ℂ) (0:Fin 1)).toContinuousLinearMap.comp
   (((ContinuousLinearMap.compL ℝ H ℝ ℂ Complex.ofRealCLM).comp
   (innerSL ℝ : H →L[ℝ] (H →L[ℝ] ℝ))).comp ((ContinuousLinearMap.mul ℝ H).flip (axis i)))
theorem metricCovector_apply (i : Fin 3) (q : H) (v : Fin 1 → H) :
    metricCovector i q v=(inner ℝ (frame i q) (v 0):ℂ) := rfl
def fromCart (A : Fin 3 → H → ℂ) (q : H) : FormFiber :=
  ∑i : Fin 3,(A i q/((Quaternion.normSq q:ℝ):ℂ)) • metricCovector i q
private theorem normDiff (q:H) : DifferentiableAt ℝ (fun q:H => ((Quaternion.normSq q:ℝ):ℂ)) q := by
  have hh : (fun p:H => ((Quaternion.normSq p:ℝ):ℂ))=(fun p:H => Complex.ofRealCLM (inner ℝ p p)) := by
    funext p;rw [Quaternion.inner_self];rfl
  rw [hh];exact Complex.ofRealCLM.differentiableAt.comp q (differentiableAt_id.inner ℝ differentiableAt_id)
set_option backward.isDefEq.respectTransparency false in
theorem fromCart_diff {A : Fin 3 → H → ℂ} {q:H} (hq : q≠0)
    (hA : ∀ i,DifferentiableAt ℝ (A i) q) : DifferentiableAt ℝ (fromCart A) q := by
  have hh : ((Quaternion.normSq q:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Quaternion.normSq_ne_zero.mpr hq)
  letI : IsBoundedSMul ℂ FormFiber := IsBoundedSMul.of_norm_smul_le fun z v =>
    v.toContinuousMultilinearMap.opNorm_smul_le z
  have each (i:Fin 3) : DifferentiableAt ℝ
      (fun p:H => (A i p / ((Quaternion.normSq p:ℝ):ℂ)) • metricCovector i p) q := by
    have hc : DifferentiableAt ℝ (fun p:H => A i p/((Quaternion.normSq p:ℝ):ℂ)) q :=
      by simpa only [div_eq_mul_inv] using (hA i).fun_mul ((normDiff q).fun_inv hh)
    exact DifferentiableAt.fun_smul (𝕜:=ℝ) (𝕜':=ℂ) (F:=FormFiber) (E:=H) hc (metricCovector i).differentiableAt
  exact DifferentiableAt.fun_sum fun i _ => each i
theorem component_fromCart (A : Fin 3 → H → ℂ) (i : Fin 3) {q:H} (hq : q≠0) :
    component (fromCart A) i q=A i q := by
  have hh : ((Quaternion.normSq q:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Quaternion.normSq_ne_zero.mpr hq)
  simp [component,fromCart,sum_apply,metricCovector_apply,frame_orthogonal,
    apply_ite,div_mul_cancel₀ _ hh]
/-- Curl of the one-form built from arbitrary differentiable coefficients, directly
in terms of Fréchet directional derivatives of those coefficients. -/
theorem fromCart_curl {A : Fin 3 → H → ℂ} {q:H} (hq : q≠0)
    (hA : ∀ i,DifferentiableAt ℝ (A i) q) :
    geoCurl (fromCart A) q=cartCurl (fun i => A i q) (fun i j => E i (A j) q) := by
  rw [geometric_curl_formula _ (fromCart_diff hq hA)]
  have hc (i : Fin 3) : component (fromCart A) i =ᶠ[𝓝 q] A i :=
    (eventually_ne_nhds hq).mono fun p hp => component_fromCart A i hp
  apply congrArg₂ cartCurl
  · funext i;exact component_fromCart A i hq
  · funext i j;unfold E;rw [(hc j).fderiv_eq]
#print axioms fromCart_curl
end AdS4CFT3.OneLoop.Frame
