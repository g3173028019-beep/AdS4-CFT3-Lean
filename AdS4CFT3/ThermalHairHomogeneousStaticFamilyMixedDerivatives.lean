import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Standard C² joint-chart hypothesis discharges radial/parameter commutation

The actual static nonlinear family tangent requires
the radial derivative of the parameter perturbation
to coincide with the parameter derivative of the
background radial gradient. For a genuine joint C²
chart this follows from the symmetric second
Fréchet derivative over ℝ, including complex-valued
fields viewed as real normed vector spaces. Here the
partial derivatives are the actual one-dimensional
mathlib derivatives along the fixed areal-coordinate
and fixed parameter lines; no formal independent
jet symmetry is postulated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem family_parameter_partial_fderiv
    {Φ:ℝ×ℝ→E} {t r:ℝ} (H:DifferentiableAt ℝ Φ (t,r)):
    deriv (fun x=>Φ (x,r)) t=fderiv ℝ Φ (t,r) (1,0):=by
  have C:HasDerivAt (fun x:ℝ=>(x,r)) (1,0) t:=(hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have D:=H.hasFDerivAt.comp_hasDerivAt t C
  exact D.deriv

theorem family_radial_partial_fderiv
    {Φ:ℝ×ℝ→E} {t r:ℝ} (H:DifferentiableAt ℝ Φ (t,r)):
    deriv (fun x=>Φ (t,x)) r=fderiv ℝ Φ (t,r) (0,1):=by
  have C:HasDerivAt (fun x:ℝ=>(t,x)) (0,1) r:=(hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
  have D:=H.hasFDerivAt.comp_hasDerivAt r C
  exact D.deriv

theorem family_parameter_of_radial_partial
    {Φ:ℝ×ℝ→E} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r)):
    HasDerivAt (fun x=>deriv (fun y=>Φ (x,y)) r)
      (fderiv ℝ (fderiv ℝ Φ) (t,r) (1,0) (0,1)) t:=by
  have F:ContDiffAt ℝ 1 (fderiv ℝ Φ) (t,r):=H.fderiv_right (by norm_num)
  have C:HasDerivAt (fun x:ℝ=>(x,r)) (1,0) t:=(hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have D:=F.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t C
  have A:=D.clm_apply (hasDerivAt_const t ((0,1):ℝ×ℝ))
  simp only [ContinuousLinearMap.map_zero,add_zero] at A
  apply A.congr_of_eventuallyEq
  have P:∀ᶠ z in 𝓝 (t,r),DifferentiableAt ℝ Φ z:=
    (H.eventually (by norm_num)).mono (fun z hz=>hz.differentiableAt (by norm_num))
  have L:Tendsto (fun x:ℝ=>(x,r)) (𝓝 t) (𝓝 (t,r)):=C.continuousAt.tendsto
  filter_upwards [L.eventually P] with x hx
  exact family_radial_partial_fderiv hx

theorem family_radial_of_parameter_partial
    {Φ:ℝ×ℝ→E} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r)):
    HasDerivAt (fun x=>deriv (fun y=>Φ (y,x)) t)
      (fderiv ℝ (fderiv ℝ Φ) (t,r) (0,1) (1,0)) r:=by
  have F:ContDiffAt ℝ 1 (fderiv ℝ Φ) (t,r):=H.fderiv_right (by norm_num)
  have C:HasDerivAt (fun x:ℝ=>(t,x)) (0,1) r:=(hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
  have D:=F.differentiableAt_one.hasFDerivAt.comp_hasDerivAt r C
  have A:=D.clm_apply (hasDerivAt_const r ((1,0):ℝ×ℝ))
  simp only [ContinuousLinearMap.map_zero,add_zero] at A
  apply A.congr_of_eventuallyEq
  have P:∀ᶠ z in 𝓝 (t,r),DifferentiableAt ℝ Φ z:=
    (H.eventually (by norm_num)).mono (fun z hz=>hz.differentiableAt (by norm_num))
  have L:Tendsto (fun x:ℝ=>(t,x)) (𝓝 r) (𝓝 (t,r)):=C.continuousAt.tendsto
  filter_upwards [L.eventually P] with x hx
  exact family_parameter_partial_fderiv hx

theorem family_mixed_parameter_radial_commute
    {Φ:ℝ×ℝ→E} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r)):
    deriv (fun x=>deriv (fun y=>Φ (x,y)) r) t=
      deriv (fun x=>deriv (fun y=>Φ (y,x)) t) r:=by
  rw [(family_parameter_of_radial_partial H).deriv,(family_radial_of_parameter_partial H).deriv]
  exact H.isSymmSndFDerivAt (by simp) (1,0) (0,1)

#print axioms family_mixed_parameter_radial_commute
end AdS4CFT3.Scalar.Thermal.Homogeneous
