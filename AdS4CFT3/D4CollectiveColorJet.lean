import AdS4CFT3.DibaryonDeterminant
import AdS4CFT3.DibaryonDeterminantJet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Actual colored, single-insertion dibaryon jets

The polarized flavor polynomial J(Y,W) is the trace of adj(Y(z)) W.
We identify its value with the genuine complex derivative on arbitrary
matrices, including singular ones; no inverse determinant is used.
As an additional separation test, padding an arbitrary d-color sample
with one marked row and column recovers its original determinant as
the marked (d+1)-color jet. This separates every homogeneous coefficient
and will prevent a boundary dictionary from being a mere dimension count.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorJet
open Matrix MvPolynomial
open DibaryonDeterminant (Fields Weight matrixPol matrixAt detPol)
abbrev S := MvPolynomial (Fin 4) ℂ

def jet {R : Type*} [CommRing R] {n : ℕ} (Z W : Matrix (Fin n) (Fin n) R) : R :=
  (Z.adjugate*W).trace

theorem by_columns {R : Type*} [CommRing R] {n : ℕ} (Z W : Matrix (Fin n) (Fin n) R) :
    jet Z W=∑ i,(Z.updateCol i (fun k=>W k i)).det := by
  unfold jet Matrix.trace
  apply Finset.sum_congr rfl; intro i _
  have e := congrFun (Matrix.cramer_eq_adjugate_mulVec Z (fun k=>W k i)) i
  exact e.symm

theorem raw_derivative {n : ℕ} (Z W : Matrix (Fin n) (Fin n) ℂ) :
    jet Z W=DibaryonDeterminantJet.insertion Z W := by
  classical
  rw [by_columns,DibaryonDeterminantJet.insertion]
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Matrix.updateCol_self]
  congr 1
  apply Finset.prod_congr rfl; intro j hj
  exact Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)

theorem actual {n : ℕ} (Z W : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun τ:ℂ=>(Z+τ • W).det) (jet Z W) 0 := by
  rw [raw_derivative]; exact DibaryonDeterminantJet.actual _ _

theorem right_cycle {R : Type*} [CommRing R] {n : ℕ} (g b : Matrix (Fin n) (Fin n) R) :
    (g.adjugate*b*g).trace=g.det*b.trace := by
  rw [Matrix.trace_mul_cycle,Matrix.mul_adjugate,Matrix.smul_mul,one_mul,
    Matrix.trace_smul,smul_eq_mul]

theorem cap_covariance {R : Type*} [CommRing R] {n : ℕ} (l r z w : Matrix (Fin n) (Fin n) R) :
    jet (l*z*r) (l*w*r)=l.det*r.det*jet z w := by
  rw [jet,Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib]
  have e : r.adjugate*(z.adjugate*l.adjugate)*(l*w*r)=
      r.adjugate*(z.adjugate*(l.adjugate*l)*w)*r := by simp [Matrix.mul_assoc]
  rw [e,right_cycle,Matrix.adjugate_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,jet]
  ring

def cap {n : ℕ} (A : Fields n) (W : Matrix (Fin n) (Fin n) ℂ) : S :=
  jet (matrixPol A) (C.mapMatrix W)

theorem apply_jet {R T : Type*} [CommRing R] [CommRing T] (h : R→+*T) {n : ℕ}
    (z w : Matrix (Fin n) (Fin n) R) :
    h (jet z w)=jet (h.mapMatrix z) (h.mapMatrix w) := by
  simp only [jet,AddMonoidHom.map_trace,← RingHom.map_adjugate]
  exact congrArg Matrix.trace (h.mapMatrix.map_mul _ _)

theorem evaluated {n : ℕ} (A : Fields n) (W : Matrix (Fin n) (Fin n) ℂ) (f : Fin 4→ℂ) :
    eval f (cap A W)=jet (matrixAt A f) W := by
  rw [cap,apply_jet]
  have a : (eval f).mapMatrix (matrixPol A)=matrixAt A f := by
    ext i j; simp [DibaryonDeterminant.matrixPol,DibaryonDeterminant.matrixAt,mul_comm]
  have b : (eval f).mapMatrix (C.mapMatrix W)=W := by ext i j; simp
  rw [a,b]

theorem actual_field {n : ℕ} (A : Fields n) (W : Matrix (Fin n) (Fin n) ℂ) (f : Fin 4→ℂ) :
    HasDerivAt (fun τ:ℂ=>(matrixAt A f+τ • W).det) (eval f (cap A W)) 0 := by
  rw [evaluated]; exact actual _ _

/-- Padding leaves exactly the old color block once the marked
flavor matrix is inserted in the new 0-th color slot. -/
def pad {n : ℕ} (A : Fields n) : Fields (n+1) := fun f i j=>
  Fin.cases 0 (fun a=>Fin.cases 0 (fun b=>A f a b) j) i

def marker (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := single 0 0 1

theorem lower_block {n : ℕ} (A : Fields n) :
    (matrixPol (pad A)).submatrix Fin.succ Fin.succ=matrixPol A := by
  ext i j; simp [DibaryonDeterminant.matrixPol,pad]

theorem marked {n : ℕ} (A : Fields n) : cap (pad A) (marker n)=detPol A := by
  have mark : C.mapMatrix (marker n)=(Matrix.single 0 0 (1:S)) := by
    ext i j
    simp [marker,Matrix.single,apply_ite]
  rw [cap,jet,mark,Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.zero_succAbove,lower_block,DibaryonDeterminant.detPol]

theorem sampled {d : ℕ} (a : Weight d) :
    cap (pad (DibaryonDeterminant.sample a)) (marker d)=monomial a.1 1 := by
  rw [marked,DibaryonDeterminant.sampled]

theorem zero_insert {n : ℕ} (A : Fields n) : cap A 0=0 := by simp [cap,jet]

end AdS4CFT3.D4CollectiveColorJet
#print axioms AdS4CFT3.D4CollectiveColorJet.actual_field
#print axioms AdS4CFT3.D4CollectiveColorJet.sampled
