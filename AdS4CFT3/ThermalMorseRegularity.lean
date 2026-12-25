import AdS4CFT3.ThermalMorseThresholds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The already-open Matsubara sheets have genuinely regular moving
boundaries. A one-step gamma recurrence isolates a strictly positive
derivative, which strict monotonicity alone would not imply. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def momentCurve (s x y:ℝ):ℝ:=‖ratioC s (vertical x y)‖^2
def sliceSymbol (s g k:ℝ):ℝ:=euclidRobin s k g
lemma momentCurve_analytic {s x:ℝ}(S:0<s)(X:0<x)(y:ℝ):AnalyticAt ℝ (momentCurve s x) y:=by
  let z:=vertical x y;have Z:0<z.re:=by rwa[vertical_re]
  have A:0<(z+(s:ℂ)).re:=by rw[Complex.add_re,Complex.ofReal_re];linarith
  have R:AnalyticAt ℂ (ratioC s) z:=((gamma_pos_analytic A).comp (x:=z) (f:=fun u:ℂ=>u+(s:ℂ)) (analyticAt_id.add analyticAt_const)).div (gamma_pos_analytic Z) (Complex.Gamma_ne_zero_of_re_pos Z)
  have V:AnalyticAt ℝ (vertical x) y:=by unfold vertical;exact analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _))
  have T:AnalyticAt ℝ (fun t=>ratioC s (vertical x t)) y:=(R.restrictScalars (𝕜:=ℝ)).comp (x:=y) (f:=vertical x) V
  have L:=(Complex.reCLM.analyticAt _).comp T
  have I:=(Complex.imCLM.analyticAt _).comp T
  have E:momentCurve s x=(fun t=>(ratioC s (vertical x t)).re*(ratioC s (vertical x t)).re+(ratioC s (vertical x t)).im*(ratioC s (vertical x t)).im):=by
    ext t;rw[momentCurve,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw[E];exact (L.mul L).add (I.mul I)
lemma momentCurve_pos {s x:ℝ}(S:0<s)(X:0<x)(y:ℝ):0<momentCurve s x y:=by
  apply sq_pos_of_pos;apply lt_of_lt_of_le (ratioR_pos S X)
  simpa only[vertical_re] using ratioC_mod (z:=vertical x y) (by rwa[vertical_re]) S
lemma momentCurve_mono {s x:ℝ}(S:0<s)(X:0<x):MonotoneOn (momentCurve s x) (Ici 0):=by
  intro a A b _ B;exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (vertical_ratio_mono S X A B)

theorem momentCurve_deriv_pos {s x y:ℝ}(S:0<s)(X:0<x)(Y:0<y):0<deriv (momentCurve s x) y:=by
  let f:=fun t:ℝ=>(x^2+t^2)/((x+s)^2+t^2)
  let h:=momentCurve s (x+1)
  let v:=2*y*((x+s)^2-x^2)/((x+s)^2+y^2)^2
  have D:0<(x+s)^2+y^2:=by positivity
  have F:HasDerivAt f v y:=by
    have J:HasDerivAt (fun t:ℝ=>t^2) (2*y) y:=by simpa using (hasDerivAt_id' y).fun_pow 2
    have T:=(J.const_add (x^2)).div (J.const_add ((x+s)^2)) D.ne'
    apply T.congr_deriv;unfold v;ring
  have VP:0<v:=by unfold v;exact div_pos (mul_pos (mul_pos two_pos Y) (sub_pos.mpr ((sq_lt_sq₀ X.le (add_pos X S).le).mpr (by linarith)))) (sq_pos_of_pos D)
  have HX:0<x+1:=by linarith
  have HD:DifferentiableAt ℝ h y:=(momentCurve_analytic S HX y).differentiableAt
  have H0:0≤deriv h y:=by
    have V:= (momentCurve_mono S HX).derivWithin_nonneg (x:=y)
    rwa[derivWithin_of_mem_nhds (Ici_mem_nhds Y)] at V
  have E:momentCurve s x=f*h:=by
    ext t;change ‖ratioC s (vertical x t)‖^2=f t*h t
    rw[vertical_ratio_step S X t,mul_pow,vertFactor_sq];rfl
  rw[E,(F.mul HD.hasDerivAt).deriv]
  exact add_pos_of_pos_of_nonneg (mul_pos VP (momentCurve_pos S HX _)) (mul_nonneg (by unfold f;positivity) H0)

lemma sliceSymbol_formula (s g:ℝ):sliceSymbol s g=fun k=>mixedPref s*momentCurve s (abscissa s g) (k/2):=by ext k;rw[sliceSymbol,euclidRobin,shifted_vert];rfl
lemma sliceSymbol_analytic {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g)(k:ℝ):AnalyticAt ℝ (sliceSymbol s g) k:=by
  rw[sliceSymbol_formula];exact analyticAt_const.mul ((momentCurve_analytic S (by unfold abscissa;linarith) _).comp (by fun_prop : AnalyticAt ℝ (fun t:ℝ=>t/2) k))
lemma sliceSymbol_deriv_neg {s g k:ℝ}(S:0<s)(U:s<1)(G:0≤g)(K:0<k):deriv (sliceSymbol s g) k<0:=by
  let x:=abscissa s g;have X:0<x:=by unfold x abscissa;linarith
  have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) k:=(hasDerivAt_id' k).div_const 2
  have V:=((momentCurve_analytic S X (k/2)).differentiableAt.hasDerivAt.comp k H).const_mul (mixedPref s)
  change HasDerivAt (fun k:ℝ=>mixedPref s*momentCurve s (abscissa s g) (k/2)) _ k at V
  rw[sliceSymbol_formula,V.deriv];exact mul_neg_of_neg_of_pos (mixedPref_neg S U) (mul_pos (momentCurve_deriv_pos S X (half_pos K)) (by norm_num))
lemma cut_left_inverse {s g q:ℝ}(S:0<s)(U:s<1)(G:0≤g)(Q:0<q):
    sliceCut s g (sliceSymbol s g q)=q:=by
  have H:sliceSymbol s g q<matEdge s g:=(momentum_strict S U G) (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) Q.le Q
  obtain ⟨P,V⟩:=sliceCut_spec S U G H
  exact (momentum_strict S U G).injOn P.le Q.le V
/-- Genuine analytic inverse of the boundary condition within any open
Matsubara sheet (away from that sheet's own onset). -/
theorem sliceCut_analytic {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(H:κ<matEdge s g):
    AnalyticAt ℝ (sliceCut s g) κ:=by
  let p:=sliceCut s g κ;obtain ⟨P,V⟩:=sliceCut_spec S U G H
  have A:AnalyticAt ℝ (sliceCut s g ∘ sliceSymbol s g) p:=by
    apply (analyticAt_id (𝕜:=ℝ) (z:=p)).congr
    filter_upwards [Ioi_mem_nhds P] with q Q;exact (cut_left_inverse S U G Q).symm
  have J:=(analyticAt_comp_iff_of_deriv_ne_zero (sliceSymbol_analytic S U G p) (sliceSymbol_deriv_neg S U G P).ne).mp A
  change AnalyticAt ℝ (sliceCut s g) (euclidRobin s (sliceCut s g κ) g) at J;rwa[V] at J
#print axioms sliceCut_analytic
end
end AdS4CFT3.Scalar.Thermal
