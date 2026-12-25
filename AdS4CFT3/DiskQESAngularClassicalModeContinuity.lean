import AdS4CFT3.DiskQESAngularMixedResponseDispatch
import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A strong sourced radial Jacobi mode with continuous source is C²
The actual p=(1−t²)/t² is nonzero at each interior depth.
Solving the literal differentiated flux equation for u″
gives a continuous second derivative whenever the
projected physical source is continuous. Thus the modal
regularity result is genuinely C² on every interior
radial strip, not just twice differentiable.
-/
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT

theorem classical_mode_second_derivative_equation {q : ℕ} {f u : ℝ→ℝ}
    (U : MixedModeResponse q f u) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (deriv u) t=(((q:ℝ)^2*angularWeight t*u t+f t)+2/t^3*deriv u t)/radialWeight t := by
  have Dp:HasDerivAt radialWeight (-2/t^3) t:=jacobi_radial_weight_d T
  have Du:HasDerivAt (deriv u) (deriv (deriv u) t) t:=(U.jets t T).2.hasDerivAt
  have E:=((Dp.fun_mul Du).deriv.symm.trans (U.equation t T).deriv)
  have P:radialWeight t≠0:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne'
  apply (eq_div_iff P).mpr
  rw [←E]
  ring

theorem classical_sourced_mode_contDiffOn_two {q : ℕ} {f u : ℝ→ℝ}
    (U : MixedModeResponse q f u) (F : ContinuousOn f (Ioo (0:ℝ) 1)):
    ContDiffOn ℝ 2 u (Ioo (0:ℝ) 1) := by
  have D0:DifferentiableOn ℝ u (Ioo (0:ℝ) 1):=fun t T=>(U.jets t T).1.differentiableWithinAt
  have D1:DifferentiableOn ℝ (deriv u) (Ioo (0:ℝ) 1):=fun t T=>(U.jets t T).2.differentiableWithinAt
  have P:ContinuousOn radialWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_radial_weight_d T).continuousAt.continuousWithinAt
  have W:ContinuousOn angularWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_angular_weight_d T).continuousAt.continuousWithinAt
  have P3:ContinuousOn (fun t:ℝ=>t^3) (Ioo (0:ℝ) 1):=continuous_id.continuousOn.pow 3
  have B:ContinuousOn (fun t:ℝ=>2/t^3) (Ioo (0:ℝ) 1):=
    continuousOn_const.div P3 (fun t T=>pow_ne_zero 3 T.1.ne')
  have C:ContinuousOn (deriv (deriv u)) (Ioo (0:ℝ) 1):=by
    have C0:ContinuousOn (fun t=>(((q:ℝ)^2*(angularWeight t*u t)+f t)+2/t^3*deriv u t)/radialWeight t) (Ioo (0:ℝ) 1):=
      ((((W.mul D0.continuousOn).const_mul ((q:ℝ)^2)).add F).add (B.mul D1.continuousOn)).div P
        (fun t T=>(div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne')
    apply C0.congr
    intro t T
    rw [classical_mode_second_derivative_equation U T]
    ring
  change ContDiffOn ℝ (1+1) u (Ioo (0:ℝ) 1)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨D0,by simp,?_⟩
  change ContDiffOn ℝ (0+1) (deriv u) (Ioo (0:ℝ) 1)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨D1,by simp,contDiffOn_zero.mpr C⟩

#print axioms classical_sourced_mode_contDiffOn_two
end AdS4CFT3.DiskQES.Angular
