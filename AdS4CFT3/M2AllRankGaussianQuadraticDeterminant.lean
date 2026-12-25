import AdS4CFT3.M2AllRankLocalizedOrdered
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # The genuine finite-dimensional quadratic-source Gaussian determinant
A quadratic source is Tr(X_s²), not (Tr X_s)². Both the numerical
gauge covariance and the source vertex reverse matrix indices. Their
composition is therefore exactly block diagonal in *ordered* color
pairs. The finite matrix determinant and every connected trace-power
coefficient factor into source-site blocks before the FI integral.
The Gaussian log-determinant identity is used only as a standard 1d
source convention; no branch of a complex square root is selected. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix Oscillatory M2FIRankTwo.Ordered
variable {N r:ℕ}
abbrev FieldColor (N r:ℕ):=Fin r×(Fin N×Fin N)
abbrev Block (N:ℕ):=Fin N×Fin N

def coloredCovariance (x:Vec N)(y:Fin r→Spinor):Matrix (FieldColor N r) (FieldColor N r) ℂ:=
  Matrix.of fun p q=>if q.2.swap=p.2 then kernel x y p.1 q.1 p.2.1 p.2.2 else 0

def sourceVertex (N:ℕ)(z:Fin r→ℂ):Matrix (FieldColor N r) (FieldColor N r) ℂ:=
  Matrix.of fun p q=>if p=(q.1,q.2.swap) then z q.1 else 0

def siteKernel (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ)(a:Block N):Matrix (Fin r) (Fin r) ℂ:=
  Matrix.of fun i j=>kernel x y i j a.1 a.2*z j

theorem ordered_covariance_reversal (x:Vec N)(y:Fin r→Spinor)(i j:Fin r)(a b:Fin N):
    kernel x y i j a b=kernel x y j i b a:=by
  rcases lt_trichotomy i j with e|e|e
  · simp [kernel,e,not_lt_of_gt e]
  · subst j;simp [kernel]
  · simp [kernel,e,not_lt_of_gt e]

theorem covariance_is_symmetric (x:Vec N)(y:Fin r→Spinor):
    (coloredCovariance x y).transpose=coloredCovariance x y:=by
  ext p q;change (if p.2.swap=q.2 then kernel x y q.1 p.1 q.2.1 q.2.2 else 0)=
    (if q.2.swap=p.2 then kernel x y p.1 q.1 p.2.1 p.2.2 else 0)
  have eq:p.2.swap=q.2↔q.2.swap=p.2:=by
    constructor <;>intro h <;>simpa only [Prod.swap_swap] using (congrArg Prod.swap h).symm
  by_cases h:p.2.swap=q.2
  · rw [if_pos h,if_pos (eq.mp h),←h];exact ordered_covariance_reversal x y _ _ _ _
  · rw [if_neg h,if_neg (fun z=>h (eq.mpr z))]

theorem actual_quadratic_source_matrix (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):
    coloredCovariance x y*sourceVertex N z=Matrix.blockDiagonal (siteKernel x y z):=by
  ext p q
  rw [Matrix.mul_apply,sum_eq_single (q.1,q.2.swap)]
  · simp only [coloredCovariance,sourceVertex,siteKernel,Matrix.of_apply,Matrix.blockDiagonal_apply,
      Prod.swap_swap,ite_true]
    by_cases e:p.2=q.2
    · simp [e]
    · simp [e,Ne.symm e]
  · intro j _ ne;simp [sourceVertex,ne]
  · simp

theorem every_connected_trace (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ)(d:ℕ):
    ((coloredCovariance x y*sourceVertex N z)^d).trace=
      ∑p:Block N,((siteKernel x y z p)^d).trace:=by
  rw [actual_quadratic_source_matrix,←Matrix.blockDiagonal_pow,Matrix.trace_blockDiagonal];rfl

def gaussianDenominator (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):ℂ:=
  ((1:Matrix (FieldColor N r) (FieldColor N r) ℂ)-(2:ℂ) • (coloredCovariance x y*sourceVertex N z)).det

theorem full_source_determinant (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):
    gaussianDenominator x y z=∏p:Block N,((1:Matrix (Fin r) (Fin r) ℂ)-(2:ℂ) • siteKernel x y z p).det:=by
  rw [gaussianDenominator,actual_quadratic_source_matrix,←Matrix.det_blockDiagonal]
  apply congrArg Matrix.det;ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.blockDiagonal_apply]
  by_cases e:i.2=j.2
  · rw [if_pos e,if_pos e];simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    have same:i=j↔i.1=j.1:=⟨congrArg Prod.fst,fun f=>Prod.ext f e⟩;simp only [same]
  · simp only [ite_eq_right e,mul_zero,sub_zero,Matrix.one_apply]
    simp [show i≠j from fun f=>e (congrArg Prod.snd f)]

theorem no_linear_tadpole (x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):
    (coloredCovariance x y*sourceVertex N z).trace=0:=by
  rw [actual_quadratic_source_matrix,Matrix.trace_blockDiagonal];apply sum_eq_zero;intro p _
  unfold Matrix.trace;apply sum_eq_zero;intro i _;simp [siteKernel,kernel]

def connectedGrade (d:ℕ)(x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):ℂ:=
  2^(d-1)/(d:ℂ)*((coloredCovariance x y*sourceVertex N z)^d).trace

theorem named_logdet_grade (d:ℕ)(x:Vec N)(y:Fin r→Spinor)(z:Fin r→ℂ):
    connectedGrade d x y z=
      2^(d-1)/(d:ℂ)*∑p:Block N,((siteKernel x y z p)^d).trace:=by
  rw [connectedGrade,every_connected_trace]

theorem no_sources_vacuum (x:Vec N)(y:Fin r→Spinor):gaussianDenominator x y (fun _=>0)=1:=by
  rw [full_source_determinant]
  have e(p:Block N):siteKernel x y (fun _=>0) p=0:=by ext i j;simp [siteKernel]
  simp [e]

#print axioms actual_quadratic_source_matrix
#print axioms full_source_determinant
#print axioms named_logdet_grade
end AdS4CFT3.M2AllRankOrdered
