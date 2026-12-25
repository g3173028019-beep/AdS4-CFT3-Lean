import AdS4CFT3.HopfLineArea
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
/-! Differential-form normalization and the Wirtinger calibration for
arbitrary lifted tangent planes of CP³, not only the CP¹ ansatz. -/
noncomputable section
namespace AdS4CFT3.HopfCalibration
open Gravity HopfReduction HopfMetric Complex
open scoped ComplexConjugate
local instance : InnerProductSpace ℝ Transverse:=InnerProductSpace.rclikeToReal ℂ Transverse
def J:Transverse→L[ℝ]Transverse:=I • ContinuousLinearMap.id ℝ Transverse
def α:Transverse→L[ℝ](Transverse [⋀^Fin 1]→L[ℝ] ℝ):=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=Transverse) (F:=ℝ) (0:Fin 1)).toLinearIsometry.toContinuousLinearMap.comp
    ((innerSL ℝ).comp J)
theorem apply_α (x v:Transverse):α x ![v]=connection x v:=by
  change inner ℝ (I • x) v=(inner ℂ x v).im
  rw [real_inner_eq_re_inner ℂ,inner_smul_left,Complex.conj_I];simp
theorem curvature (x v w:Transverse):extDeriv α x ![v,w]=2*(inner ℂ v w).im:=by
  rw [extDeriv,α.hasFDerivAt.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,zero_lt_one,if_true,pow_zero,pow_one,one_smul,neg_smul]
  change α v ![w]+ -(α w ![v])=_
  rw [apply_α,apply_α,connection,connection,←inner_conj_symm w v,Complex.conj_im];ring
theorem closed:extDeriv (extDeriv α)=0:=extDeriv_extDeriv (r:=2) α.contDiff (by norm_num)
theorem actual_pullback {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f:P→Transverse} {x:P}
    (hf:ContDiffAt ℝ 2 f x) (v w:P):
    extDeriv (fun p=>(α (f p)).compContinuousLinearMap (fderiv ℝ f p)) x ![v,w]=
      2*(inner ℂ (fderiv ℝ f x v) (fderiv ℝ f x w)).im:=by
  rw [extDeriv_pullback α.differentiableAt hf (by norm_num)]
  change extDeriv α (f x) ((fderiv ℝ f x) ∘ ![v,w])=_
  rw [show (⇑(fderiv ℝ f x) ∘ ![v,w])=![fderiv ℝ f x v,fderiv ℝ f x w] by funext i;fin_cases i <;> rfl,curvature]
theorem polarization (u:SevenSphere) (v w:Transverse):
    inner ℂ v w=inner ℂ (hor u.val v) (hor u.val w)+conj (coeff u.val v)*coeff u.val w:=by
  have hv:inner ℂ (hor u.val v) u.val=0:=by rw [←inner_conj_symm,perpendicular (nonzero u),map_zero]
  calc inner ℂ v w=inner ℂ (hor u.val v+coeff u.val v • u.val) (hor u.val w+coeff u.val w • u.val):=by simp [hor]
       _=_:=by simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,perpendicular (nonzero u),hv,mul_zero,zero_add,add_zero,inner_self_eq_norm_sq_to_K,norm_one];norm_num;ring
theorem tangential (u:SevenSphere) {v w:Transverse} (h:(inner ℂ u.val v).re=0) (j:(inner ℂ u.val w).re=0):
    (inner ℂ v w).im=(inner ℂ (hor u.val v) (hor u.val w)).im:=by
  have cv (a:Transverse):coeff u.val a=inner ℂ u.val a:=by simp [coeff,norm_one]
  rw [polarization u,cv,cv,Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,h,j];ring
def ω (u:SevenSphere) (v w:Transverse):ℝ:=(inner ℂ (hor u.val v) (hor u.val w)).im
def area (u:SevenSphere) (v w:Transverse):ℝ:=
  let a:=hor u.val v;let b:=hor u.val w;Real.sqrt (‖a‖^2*‖b‖^2-(inner ℂ a b).re^2)
theorem wirtinger (u:SevenSphere) (v w:Transverse):|ω u v w|≤area u v w:=by
  let a:=hor u.val v;let b:=hor u.val w
  have cs:=norm_inner_le_norm a b (𝕜:=ℂ)
  have cs2:=sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg b)) |>.2 cs
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow] at cs2
  change |(inner ℂ a b).im|≤Real.sqrt _
  apply Real.le_sqrt_of_sq_le;rw [sq_abs];nlinarith
theorem curvature_bound (u:SevenSphere) {v w:Transverse} (h:(inner ℂ u.val v).re=0) (j:(inner ℂ u.val w).re=0):
    |extDeriv α u.val ![v,w]|≤2*area u v w:=by
  rw [curvature,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),tangential u h j]
  exact mul_le_mul_of_nonneg_left (wirtinger u v w) (by norm_num)
end AdS4CFT3.HopfCalibration
#print axioms AdS4CFT3.HopfCalibration.actual_pullback
#print axioms AdS4CFT3.HopfCalibration.curvature_bound
