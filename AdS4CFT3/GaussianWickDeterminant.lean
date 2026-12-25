import AdS4CFT3.GaussianWickQuadratic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Normalized matrix Wick determinant, with no Gaussian-measure or nonsingularity hypothesis
Jacobi's differential identity uses alternating rows, then a coefficientwise
geometric resolvent and the proved labeled Wick recursion give the exact determinant. -/
namespace AdS4CFT3.GaussianWickDeterminant
noncomputable section
open GaussianWickQuadratic PowerSeries Matrix Finset
open scoped BigOperators
section Jacobi
variable {R ι:Type*} [CommRing R] [Algebra ℝ R] [DecidableEq ι]
lemma Dprod (D:Derivation ℝ R R) (f:ι→R) (s:Finset ι) :
    D (∏ i∈s,f i)=∑j∈s,D (f j)*(∏i∈s.erase j,f i) := by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Derivation.leibniz,ih,Finset.sum_insert ha,Finset.erase_insert ha]
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [add_comm _ ((∏i∈s,f i)*D (f a)),mul_comm (∏i∈s,f i)]
    congr 1;apply Finset.sum_congr rfl; intro i hi
    rw [Finset.erase_insert_of_ne (by rintro rfl;exact ha hi),Finset.prod_insert
      (fun h=>ha (Finset.mem_of_mem_erase h))];ring
variable [Fintype ι]
lemma det_rows (A:Matrix ι ι R):A.det=∑σ:Equiv.Perm ι, ((Equiv.Perm.sign σ:ℤ):R)*∏ i,A i (σ i) := by
  rw [←Matrix.det_transpose A,Matrix.det_apply'];rfl
lemma deriv_rows (D:Derivation ℝ R R) (A:Matrix ι ι R) :
    D A.det=∑i,(A.updateRow i (fun k=>D (A i k))).det := by
  rw [det_rows,map_sum]
  have hw (x:ℤ) (y:R):D ((x:R)*y)=(x:R)*D y:=by
    rw [Derivation.leibniz,show D (x:R)=0 by rw [←map_intCast (algebraMap ℝ R) x,D.map_algebraMap]]
    simp [smul_eq_mul]
  simp_rw [hw,Dprod,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [det_rows];apply sum_congr rfl;intro σ _
  congr 1
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>(A.updateRow i (fun k=>D (A i k))) j (σ j))
    (Finset.mem_univ i),Matrix.updateRow_self]
  congr 1;apply prod_congr rfl;intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
theorem determinant_ode (D:Derivation ℝ R R) (A B:Matrix ι ι R)
    (h:∀i j,D (A i j)=(B*A) i j) : D A.det=B.trace*A.det := by
  rw [deriv_rows,Matrix.trace,Finset.sum_mul];apply sum_congr rfl;intro i _
  have eq:(fun k=>D (A i k))=∑j,B i j • A j := by
    funext j;rw [h,Matrix.mul_apply];simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq,Matrix.det_updateRow_sum];rfl
end Jacobi
abbrev PS := PowerSeries ℝ
abbrev Cx := PowerSeries.C (R:=ℝ)
abbrev Xx : PS := PowerSeries.X
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def liftM (A:Matrix ι ι ℝ) : Matrix ι ι PS := A.map Cx
def pencil (A:Matrix ι ι ℝ) : Matrix ι ι PS := 1-Xx • liftM A
def matrixRes (A:Matrix ι ι ℝ) : Matrix ι ι PS := fun i j=>PowerSeries.mk (fun n=>(A^(n+1)) i j)
lemma res_mul (A:Matrix ι ι ℝ):matrixRes A*pencil A=liftM A := by
  rw [pencil,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  ext i j n
  have hh (m:ℕ):coeff m ((matrixRes A*liftM A) i j)=(A^(m+1)*A) i j := by
    simp only [Matrix.mul_apply,map_sum,liftM,Matrix.map_apply,matrixRes,coeff_mul_C,coeff_mk]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,matrixRes,coeff_mk]
  cases n with
  | zero=>simp [coeff_zero_eq_constantCoeff_apply,liftM,Xx,Cx]
  | succ m=>
    rw [show coeff (m+1) (Xx*((matrixRes A*liftM A) i j))=coeff m ((matrixRes A*liftM A) i j) from
      by simpa only [pow_one,mul_comm Xx] using coeff_mul_X_pow ((matrixRes A*liftM A) i j) 1 m,hh,
      pow_succ A (m+1),sub_self]
    simp [liftM,coeff_C,Cx]
lemma pencil_ode (A:Matrix ι ι ℝ) : PowerSeries.derivative (pencil A).det=
    -(matrixRes A).trace*(pencil A).det := by
  rw [←Matrix.trace_neg]
  apply determinant_ode
  intro i j
  rw [Matrix.neg_mul,res_mul]
  simp only [pencil,liftM,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,map_sub,Derivation.leibniz,PowerSeries.derivative_C,PowerSeries.derivative_X,
    smul_zero,smul_eq_mul,mul_one,zero_add]
  by_cases h:i=j <;> simp [Matrix.one_apply,h]
lemma res_trace (V M:Matrix ι ι ℝ) : (matrixRes (transfer V M)).trace=traceSeries V M := by
  ext n;simp [Matrix.trace,Matrix.diag,matrixRes,traceSeries,coeff_mk]
lemma pencil_unit (A:Matrix ι ι ℝ) : constantCoeff (pencil A).det=1 := by
  rw [RingHom.map_det]
  have hu:(pencil A).map (PowerSeries.constantCoeff (R:=ℝ))=1:=by
    ext i j;by_cases h:i=j <;> simp [pencil,Matrix.one_apply,Xx,h]
  change ((pencil A).map (PowerSeries.constantCoeff (R:=ℝ))).det=1
  rw [hu,Matrix.det_one]
lemma gaussian_unit (V M:Matrix ι ι ℝ) : constantCoeff (gaussianSeries V M)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,gaussianSeries,coeff_mk]
  simp [genCoeff,wick]
theorem gaussian_wick_determinant (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) :
    gaussianSeries V M^2*(pencil (transfer V M)).det=1 := by
  apply PowerSeries.derivative.ext
  · rw [PowerSeries.derivative_one,pow_two,Derivation.leibniz,Derivation.leibniz,pencil_ode,res_trace]
    simp only [smul_eq_mul]
    linear_combination gaussianSeries V M*(pencil (transfer V M)).det*wick_quadratic_ode V M hV hM
  · simp [gaussian_unit,pencil_unit]
#print axioms determinant_ode
#print axioms gaussian_wick_determinant
end
end AdS4CFT3.GaussianWickDeterminant
