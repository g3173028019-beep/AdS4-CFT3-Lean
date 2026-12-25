import AdS4CFT3.RoundThreeFrame
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
/-! # Matrix-coefficient modes as actual functions on the unit quaternion 3-sphere
For a fixed complex covector (x,y), take the two components of its
product with the fundamental SU(2) matrix of q; their degree-ℓ homogeneous
polynomials carry the right-action angular ladders. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Quaternion Complex
open scoped Quaternion
private def coord (f : H →ₗ[ℝ] ℝ) : H →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp f.toContinuousLinearMap
def aCL (x y : ℂ) : H →L[ℝ] ℂ :=
  x • (coord (QuaternionAlgebra.reₗ _ _ _)-I • coord (QuaternionAlgebra.imKₗ _ _ _))+
  y • ((-I) • coord (QuaternionAlgebra.imIₗ _ _ _)+coord (QuaternionAlgebra.imJₗ _ _ _))
def bCL (x y : ℂ) : H →L[ℝ] ℂ :=
  x • ((-I) • coord (QuaternionAlgebra.imIₗ _ _ _)-coord (QuaternionAlgebra.imJₗ _ _ _))+
  y • (coord (QuaternionAlgebra.reₗ _ _ _)+I • coord (QuaternionAlgebra.imKₗ _ _ _))
private theorem a_form (x y : ℂ) (q : H) :
    aCL x y q=x*((q.re:ℂ)-I*q.imK)+y*(-I*q.imI+q.imJ) := rfl
private theorem b_form (x y : ℂ) (q : H) :
    bCL x y q=x*(-I*q.imI-q.imJ)+y*((q.re:ℂ)+I*q.imK) := rfl
/-- Columns of the actual matrix coefficient transform under right multiplication
by the three unit imaginary quaternions. -/
theorem column_axes (x y : ℂ) (q : H) (i : Fin 3) :
    aCL x y (frame i q)=![-I*bCL x y q,bCL x y q,-I*aCL x y q] i ∧
    bCL x y (frame i q)=![-I*aCL x y q,-aCL x y q,I*bCL x y q] i := by
  fin_cases i <;> constructor <;>
    simp [a_form,b_form,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
def mode (x y : ℂ) (r s : ℕ) (q : H) : ℂ := (aCL x y q)^r*(bCL x y q)^s
def E (i : Fin 3) (f : H → ℂ) (q : H) : ℂ := fderiv ℝ f q (frame i q)
theorem fderiv_mode (x y : ℂ) (r s : ℕ) (q v : H) :
    fderiv ℝ (mode x y r s) q v=
    (r:ℂ)*(aCL x y q)^(r-1)*(aCL x y v)*(bCL x y q)^s+
    (s:ℂ)*(bCL x y q)^(s-1)*(bCL x y v)*(aCL x y q)^r := by
  change fderiv ℝ ((fun z => (aCL x y z)^r)*(fun z => (bCL x y z)^s)) q v=_
  rw [((aCL x y).hasFDerivAt.pow r |>.mul ((bCL x y).hasFDerivAt.pow s)).fderiv]
  simp [mul_comm,mul_left_comm,mul_assoc,add_comm]
private theorem pow_lower (z : ℂ) (r : ℕ) : (r:ℂ)*z^(r-1)*z=(r:ℂ)*z^r := by
  cases r with
  | zero => simp
  | succ r => simp [pow_succ,mul_assoc]
/-- True Fréchet directional derivatives; negative indices have zero coefficient. -/
theorem mode_ladders (x y : ℂ) (r s : ℕ) (q : H) :
    E 0 (mode x y r s) q= -I*((r:ℂ)*mode x y (r-1) (s+1) q+
      (s:ℂ)*mode x y (r+1) (s-1) q) ∧
    E 1 (mode x y r s) q=(r:ℂ)*mode x y (r-1) (s+1) q-
      (s:ℂ)*mode x y (r+1) (s-1) q ∧
    E 2 (mode x y r s) q= -I*((r:ℂ)-s)*mode x y r s q := by
  simp only [E,fderiv_mode]
  obtain ⟨ha0,hb0⟩:=column_axes x y q 0
  obtain ⟨ha1,hb1⟩:=column_axes x y q 1
  obtain ⟨ha2,hb2⟩:=column_axes x y q 2
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at ha0 hb0 ha1 hb1 ha2 hb2
  change aCL x y (frame 2 q) = -I*aCL x y q at ha2
  change bCL x y (frame 2 q) = I*bCL x y q at hb2
  rw [ha0,hb0,ha1,hb1,ha2,hb2]
  simp only [mode,pow_succ]
  constructor
  · ring
  constructor
  · ring
  · linear_combination -I*(bCL x y q)^s*pow_lower (aCL x y q) r+
      I*(aCL x y q)^r*pow_lower (bCL x y q) s
#print axioms mode_ladders
end AdS4CFT3.OneLoop.Frame
