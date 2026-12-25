import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount
import AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Actual non-diagonal mixed trace on an invertible reference-letter chart

Fix an invertible color letter A_0, and write each letter as
M_a A_0. The true bifundamental action becomes conjugation on
the physical ratio matrices M_a and two-sided action on A_0.
Every ordered mixed matrix trace tr(M_0^{r_0}...M_3^{r_3})
is an actual conjugation invariant, without needing to commute
the matrices. On diagonal ratios it is exactly the mixed
Cartesian row trace of the corresponding physical exponent.
This supplies a genuine non-diagonal trace lift on the reference
chart, not a presumed global polynomial or protected quantum OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualReferenceRatioTrace
open Matrix MvPolynomial
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters colorAction)
open D4FluxActualMultiflavorResidualRing (Row trace trace_value)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
abbrev UnitMat (n:ℕ):=(Mat n)ˣ
def conjugateMatrix {n:ℕ} (U:UnitMat n):Mat n→+*Mat n where
  toFun M:=(U:Mat n)*M*(↑U⁻¹:Mat n)
  map_zero':=by simp
  map_one':=by rw [Matrix.mul_one,Units.mul_inv]
  map_add' A B:=by simp only [Matrix.mul_add,Matrix.add_mul]
  map_mul' A B:=by
    have E:(↑U⁻¹:Mat n)*(↑U:Mat n)=1:=Units.inv_mul U
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (↑U⁻¹:Mat n) (↑U:Mat n),E,Matrix.one_mul]
def conjugateLetters {n:ℕ} (U:UnitMat n) (M:Letters n):Letters n:=
  fun a=>conjugateMatrix U (M a)
theorem conjugate_trace {n:ℕ} (U:UnitMat n) (M:Mat n):
    Matrix.trace (conjugateMatrix U M)=Matrix.trace M:=Matrix.trace_units_conj U M
def ratioWord {n:ℕ} (M:Letters n) (r:Row):Mat n:=
  M 0^r 0*M 1^r 1*M 2^r 2*M 3^r 3
def ratioTrace {n:ℕ} (M:Letters n) (r:Row):ℂ:=Matrix.trace (ratioWord M r)
theorem ratioWord_conjugate {n:ℕ} (U:UnitMat n) (M:Letters n) (r:Row):
    ratioWord (conjugateLetters U M) r=conjugateMatrix U (ratioWord M r):=by
  simp [ratioWord,conjugateLetters,map_mul,map_pow]
theorem ratioTrace_invariant {n:ℕ} (U:UnitMat n) (M:Letters n) (r:Row):
    ratioTrace (conjugateLetters U M) r=ratioTrace M r:=by
  rw [ratioTrace,ratioWord_conjugate,conjugate_trace]
  rfl
theorem diagonal_ratio_trace {n:ℕ} (z:Fin n→Fin 4→ℂ) (r:Row):
    ratioTrace (diagonalLetters z) r=eval (fun ia:Slot n=>z ia.1 ia.2) (trace r):=by
  rw [ratioTrace,ratioWord,trace_value]
  simp only [diagonalLetters,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Pi.mul_apply,Pi.pow_apply]
  apply Finset.sum_congr rfl;intro i _
  simp [Fin.prod_univ_four,mul_assoc]
structure ReferenceChart (n:ℕ) where
  base:UnitMat n
  ratio:Letters n
  ratio_zero:ratio 0=1
def realized {n:ℕ} (x:ReferenceChart n):Letters n:=
  fun a=>x.ratio a*(x.base:Mat n)
theorem realized_reference {n:ℕ} (x:ReferenceChart n):realized x 0=x.base.val:=by
  rw [realized,x.ratio_zero,Matrix.one_mul]
def gauge {n:ℕ} (U W:UnitMat n) (x:ReferenceChart n):ReferenceChart n where
  base:=U*x.base*W
  ratio:=conjugateLetters U x.ratio
  ratio_zero:=by simp [conjugateLetters,x.ratio_zero]
theorem chart_covariance {n:ℕ} (U W:UnitMat n) (x:ReferenceChart n):
    realized (gauge U W x)=colorAction U.val W.val (realized x):=by
  funext a
  change ((U:Mat n)*x.ratio a*(↑U⁻¹:Mat n))*((↑U:Mat n)*(↑x.base:Mat n)*(↑W:Mat n))=
    (↑U:Mat n)*(x.ratio a*(↑x.base:Mat n))*(↑W:Mat n)
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (↑U⁻¹:Mat n) (↑U:Mat n),Units.inv_mul,Matrix.one_mul]
def ratioChart {n:ℕ} (B:UnitMat n) (A:Letters n) (h:A 0=B.val):ReferenceChart n where
  base:=B
  ratio:=fun a=>A a*(↑B⁻¹:Mat n)
  ratio_zero:=by rw [h,Units.mul_inv]
theorem ratioChart_recovers {n:ℕ} (B:UnitMat n) (A:Letters n) (h:A 0=B.val):
    realized (ratioChart B A h)=A:=by
  funext a
  change A a*(↑B⁻¹:Mat n)*(↑B:Mat n)=A a
  rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
theorem chart_recovered {n:ℕ} (x:ReferenceChart n):
    ratioChart x.base (realized x) (realized_reference x)=x:=by
  cases x with
  | mk B M h=>
    have E:(fun a=>M a*(↑B:Mat n)*(↑B⁻¹:Mat n))=M:=by
      funext a
      rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    change ReferenceChart.mk B (fun a=>M a*(↑B:Mat n)*(↑B⁻¹:Mat n)) _=ReferenceChart.mk B M h
    congr 1
theorem chart_relative_det {n p:ℕ} (U W:UnitMat n) (x:ReferenceChart n):
    ((gauge U W x).base.val.det)^p=
      (U.val.det)^p*(W.val.det)^p*(x.base.val.det)^p:=by
  change ((U.val*x.base.val*W.val).det)^p=_
  rw [Matrix.det_mul,Matrix.det_mul,mul_pow,mul_pow];ring
end AdS4CFT3.D4FluxActualReferenceRatioTrace
#print axioms AdS4CFT3.D4FluxActualReferenceRatioTrace.chart_covariance
#print axioms AdS4CFT3.D4FluxActualReferenceRatioTrace.diagonal_ratio_trace
