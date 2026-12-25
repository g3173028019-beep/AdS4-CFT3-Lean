import AdS4CFT3.RoundThreeFrame
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
/-! # Geometric curl from the actual exterior derivative on the round S³ -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Quaternion VectorField ContinuousAlternatingMap Finset
open scoped Quaternion
abbrev OneForm := H → H [⋀^Fin 1]→L[ℝ] ℂ
def component (ω : OneForm) (i : Fin 3) (q : H) : ℂ := ω q (fun _ => frame i q)
private theorem d_pair (ω : OneForm) {q : H} (hω : DifferentiableAt ℝ ω q)
    (U V : H → H) (hU : DifferentiableAt ℝ U q) (hV : DifferentiableAt ℝ V q) :
    extDeriv ω q ![U q,V q]=
    fderiv ℝ (fun p => ω p (fun _ => V p)) q (U q)-
    fderiv ℝ (fun p => ω p (fun _ => U p)) q (V q)-
    ω q (fun _ => lieBracket ℝ U V q) := by
  let W : Fin 2 → H → H := ![U,V]
  have hW : ∀ i, DifferentiableAt ℝ (W i) q := by intro i;fin_cases i;exact hU;exact hV
  have hh:=extDeriv_apply_vectorField (n:=0) (V:=W) hω hW
  have hv : (fun i => W i q)=![U q,V q] := by funext i;fin_cases i <;> rfl
  have hc0 (p : H) : (0 : Fin 2).removeNth (W · p)=(fun _ => V p) := by funext i;fin_cases i;rfl
  have hc1 (p : H) : (1 : Fin 2).removeNth (W · p)=(fun _ => U p) := by funext i;fin_cases i;rfl
  have hs (z:H) : ![z]=(fun _ => z) := by funext i;fin_cases i;rfl
  rw [hv,Fin.sum_univ_two] at hh
  simp_rw [hc0,hc1] at hh
  have htail (z:H) (ll:Fin 0 → H) : Matrix.vecCons z ll=(fun _ => z) := by
    funext i;fin_cases i;rfl
  simpa [Fin.sum_univ_one,W,sub_eq_add_neg,htail] using hh
private theorem frame_diff (i : Fin 3) (q : H) : DifferentiableAt ℝ (frame i) q :=
  ((ContinuousLinearMap.mul ℝ H).flip (axis i)).differentiableAt
theorem round_d_pair (ω : OneForm) {q : H} (hω : DifferentiableAt ℝ ω q) (i j : Fin 3) :
    extDeriv ω q ![frame i q,frame j q]=
    fderiv ℝ (component ω j) q (frame i q)-fderiv ℝ (component ω i) q (frame j q)-
    ω q (fun _ => ∑k : Fin 3,(2*eps i j k) • frame k q) := by
  rw [d_pair ω hω _ _ (frame_diff i q) (frame_diff j q),frame_lie_bracket]
  rfl
/-- Orientation chosen so left-invariant one-forms have positive curl +2.
For an oriented ON triple, the x component of −⋆d is −dω(E_y,E_z). -/
def geoCurl (ω : OneForm) (q : H) : Fin 3 → ℂ :=
  ![-extDeriv ω q ![frame 1 q,frame 2 q],
    -extDeriv ω q ![frame 2 q,frame 0 q],
    -extDeriv ω q ![frame 0 q,frame 1 q]]
def cartCurl (A : Fin 3 → ℂ) (eA : Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2*A 0-eA 1 2+eA 2 1,2*A 1-eA 2 0+eA 0 2,2*A 2-eA 0 1+eA 1 0]
private theorem form_twice (ω : OneForm) (q v : H) :
    ω q (fun _ => (2:ℝ) • v)=2*ω q (fun _ => v) := by
  have h:= (ω q).map_update_smul (fun _ => v) (0:Fin 1) (2:ℝ) v
  have hh : Function.update (fun _ : Fin 1 => v) 0 ((2:ℝ) • v)=(fun _ => (2:ℝ) • v) := by
    funext i;fin_cases i;simp
  rw [hh] at h
  simpa [Algebra.smul_def] using h
theorem geometric_curl_formula (ω : OneForm) {q : H} (hω : DifferentiableAt ℝ ω q) :
    geoCurl ω q=cartCurl (fun i => component ω i q)
      (fun i j => fderiv ℝ (component ω j) q (frame i q)) := by
  ext k;fin_cases k <;>
    simp [geoCurl,cartCurl,round_d_pair ω hω,eps,Fin.sum_univ_three,form_twice,component] <;> ring
#print axioms geometric_curl_formula
end AdS4CFT3.OneLoop.Frame
