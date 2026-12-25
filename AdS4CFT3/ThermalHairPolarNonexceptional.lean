import AdS4CFT3.ThermalHairPolarHyperbolicHessian
import AdS4CFT3.ThermalHairPolarScalarDescent

/-!
# Extracting scalar-mode tensor and vector coefficients

The tensor harmonic is not set nonzero by fiat. Its divergence, computed
from the actual derivatives of the trace-free Hessian, yields a nonzero
multiple of dY at some point of any nonconstant compact harmonic with
λ≥0. Therefore the trace-free angular Einstein equation determines a
true constraint that cannot disappear into an exceptional angular mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open HorizonVector

theorem tf_yy_y (P : ScalarPotential) (lam y x : ℝ) :
    HasDerivAt (fun t=>(hessianTF P lam t x).yy) (hessianTFy P lam y x).yy y := by
  have h:=((P.dy.yY y x).const_mul 2).div_const 2
  have v:=((P.valY y x).const_mul lam).div_const 2
  exact (h.fun_add v).congr_deriv (by simp [hessianTFy,strainY,exactForm,Form.jet])

theorem tf_yx_y (P : ScalarPotential) (lam y x : ℝ) :
    HasDerivAt (fun t=>(hessianTF P lam t x).yx) (hessianTFy P lam y x).yx y := by
  have h:=(((P.dx.yY y x).fun_sub (P.dx.valY y x)).fun_add
    ((P.dy.xY y x).fun_sub (P.dx.valY y x))).div_const 2
  apply h.congr_deriv
  simp [hessianTFy,strainY,Form.jet,exactForm]; ring

theorem tf_yx_x (P : ScalarPotential) (lam y x : ℝ) :
    HasDerivAt (fun t=>(hessianTF P lam y t).yx) (hessianTFx P lam y x).yx x := by
  have h:=(((P.dx.yX y x).fun_sub (P.dx.valX y x)).fun_add
    ((P.dy.xX y x).fun_sub (P.dx.valX y x))).div_const 2
  apply h.congr_deriv
  simp [hessianTFx,strainX,Form.jet,exactForm]; ring

theorem tf_xx_x (P : ScalarPotential) (lam y x : ℝ) :
    HasDerivAt (fun t=>(hessianTF P lam y t).xx) (hessianTFx P lam y x).xx x := by
  have a:=((((P.dx.xX y x).fun_add ((P.dy.valX y x).const_mul ((Real.exp y)^2))).const_mul 2).div_const 2)
  have b:=((((P.valX y x).const_mul lam).mul_const ((Real.exp y)^2)).div_const 2)
  apply (a.fun_add b).congr_deriv
  simp [hessianTFx,strainX,Form.jet,exactForm]

def scalarTensorZero (P : ScalarPotential) (lam : ℝ) := ∀ y x,
  (hessianTF P lam y x).yy=0 ∧ (hessianTF P lam y x).yx=0 ∧ (hessianTF P lam y x).xx=0

theorem no_exceptional_hessian {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential} {lam : ℝ}
    (H : ScalarHarmonic T P lam) : ¬scalarTensorZero P lam := by
  obtain ⟨y,x,nz⟩:=H.nonconstant
  intro zero
  have ay:= (tf_yy_y P lam y x).deriv
  have by':= (tf_yx_y P lam y x).deriv
  have bx:= (tf_yx_x P lam y x).deriv
  have cx:= (tf_xx_x P lam y x).deriv
  rw [show (fun t=>(hessianTF P lam t x).yy)=(fun _=>0) from funext (fun t=>(zero t x).1),deriv_const] at ay
  rw [show (fun t=>(hessianTF P lam t x).yx)=(fun _=>0) from funext (fun t=>(zero t x).2.1),deriv_const] at by'
  rw [show (fun t=>(hessianTF P lam y t).yx)=(fun _=>0) from funext (fun t=>(zero y t).2.1),deriv_const] at bx
  rw [show (fun t=>(hessianTF P lam y t).xx)=(fun _=>0) from funext (fun t=>(zero y t).2.2),deriv_const] at cx
  have D:=hessian_tf_divergence H.eigen y x
  have p:-(1+lam/2)≠0:=by linarith [H.nonnegative]
  rw [divSym,←ay,←bx,←cx,←by',(zero y x).1,(zero y x).2.1,(zero y x).2.2] at D
  have A:=congrArg Prod.fst D; have B:=congrArg Prod.snd D
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_div,mulPair] at A B
  apply nz; exact Prod.ext ((mul_eq_zero.mp A.symm).resolve_left p) ((mul_eq_zero.mp B.symm).resolve_left p)

/-- Coefficients depend only on orbit coordinates. Thus a tensor
equation at all angular points really implies vanishing of its one
common orbit coefficient, and analogously for the mixed gradient. -/
theorem tensor_extract {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential} {lam c : ℝ}
    (H : ScalarHarmonic T P lam)
    (eq : ∀ y x,c*(hessianTF P lam y x).yy=0 ∧ c*(hessianTF P lam y x).yx=0 ∧
      c*(hessianTF P lam y x).xx=0) : c=0 := by
  by_contra n
  apply no_exceptional_hessian H
  intro y x; obtain ⟨a,b,d⟩:=eq y x
  exact ⟨(mul_eq_zero.mp a).resolve_left n,(mul_eq_zero.mp b).resolve_left n,(mul_eq_zero.mp d).resolve_left n⟩

theorem vector_extract {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential} {lam c : ℝ}
    (H : ScalarHarmonic T P lam) (eq : ∀ y x,mulPair c (P.grad y x)=(0,0)) : c=0 := by
  obtain ⟨y,x,nz⟩:=H.nonconstant
  by_contra n
  have a:=congrArg Prod.fst (eq y x)
  have b:=congrArg Prod.snd (eq y x)
  exact nz (Prod.ext ((mul_eq_zero.mp a).resolve_left n) ((mul_eq_zero.mp b).resolve_left n))

#print axioms tensor_extract
end AdS4CFT3.Scalar.Thermal.Polar
