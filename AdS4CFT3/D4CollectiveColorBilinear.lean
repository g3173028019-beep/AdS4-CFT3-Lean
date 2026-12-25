import AdS4CFT3.D4CollectiveColorHessian
import AdS4CFT3.D4CollectiveColorWard
import AdS4CFT3.D4CollectiveApolar

/-! # Finite color separates every two-mark flavor symbol

Two ordered marker sources distinguish the two insertion labels
before fermion exchange is taken. Even at exact finite rank N=d+2,
one can read out every mixed flavor pair and every degree-d
coefficient: two distinguished color rows implement two successive
cofactors, leaving the old monomial determinant on the other colors.
This is a gauge-covariant family of actual field configurations, not
a large-N assumption or a formal count of possible tensor slots. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorBilinear
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveColorHessian (Mat hessian)
open D4CollectiveColorJet (jet cap marker pad)
open DibaryonDeterminant (Fields Weight matrixPol matrixAt detPol)
open D4CollectiveApolar (pair mass)
abbrev Ins (d : ℕ) := Fields (d+2) × Fields (d+2) × Fields (d+2)
abbrev Tensor (d : ℕ) := F→F→H d

def kernel {n : ℕ} (A : Fields n) (U V : Mat n ℂ) : P :=
  hessian (matrixPol A) (C.mapMatrix U) (C.mapMatrix V)

theorem eval_pencil {n : ℕ} (A : Fields n) (z : F→ℂ) :
    (eval z).mapMatrix (matrixPol A)=matrixAt A z := by
  apply Matrix.ext; intro i j
  simp [DibaryonDeterminant.matrixPol,DibaryonDeterminant.matrixAt,mul_comm]

theorem evaluated {n : ℕ} (A : Fields n) (U V : Mat n ℂ) (z : F→ℂ) :
    eval z (kernel A U V)=hessian (matrixAt A z) U V := by
  rw [kernel,D4CollectiveColorHessian.mapped,eval_pencil]
  have fix (B : Mat n ℂ) : (eval z).mapMatrix (C.mapMatrix B)=B := by ext; simp
  rw [fix,fix]

theorem mixed_field_derivative {n : ℕ} (A : Fields n) (U V : Mat n ℂ) (z : F→ℂ) :
    deriv (fun s:ℂ=>deriv (fun t:ℂ=>(matrixAt A z+s • V+t • U).det) 0) 0=
      eval z (kernel A U V) := by
  rw [D4CollectiveColorHessian.mixed_derivative,evaluated]

theorem kernel_sym {n : ℕ} (A : Fields n) (U V : Mat n ℂ) : kernel A U V=kernel A V U :=
  D4CollectiveColorHessian.symmetric _ _ _

theorem kernel_zero {n : ℕ} (A : Fields n) (U : Mat n ℂ) : kernel A U 0=0 := by
  rw [kernel,map_zero,D4CollectiveColorHessian.zero_right]

theorem zero_kernel {n : ℕ} (A : Fields n) (V : Mat n ℂ) : kernel A 0 V=0 := by
  rw [kernel_sym,kernel_zero]

theorem corner {n : ℕ} (Z : Mat (n+1) ℂ) :
    jet Z (marker n)=(Z.submatrix Fin.succ Fin.succ).det := by
  simp only [jet,marker,Matrix.trace_mul_comm _ (Matrix.single _ _ _),Matrix.trace_single_mul,
    one_smul,Matrix.adjugate_fin_succ_eq_det_submatrix]; simp [Fin.zero_succAbove]

def inside {n : ℕ} (V : Mat n ℂ) : Mat (n+1) ℂ :=
  fun i j=>Fin.cases 0 (fun a=>Fin.cases 0 (fun b=>V a b) j) i

theorem lower {n : ℕ} (V : Mat n ℂ) :
    (inside V).submatrix Fin.succ Fin.succ=V := by apply Matrix.ext; intros; rfl

/-- No assumption that the unmarked block is invertible. -/
theorem lower_jet {n : ℕ} (Z V : Mat (n+1) ℂ) :
    hessian Z (marker n) V=jet (Z.submatrix Fin.succ Fin.succ) (V.submatrix Fin.succ Fin.succ) := by
  have D:=D4CollectiveColorHessian.actual Z (marker n) V
  simp only [corner,Matrix.submatrix_add,Matrix.submatrix_smul] at D
  exact D.unique (D4CollectiveColorJet.actual _ _)

theorem lower_pencil {n : ℕ} (A : Fields n) (z : F→ℂ) :
    (matrixAt (pad A) z).submatrix Fin.succ Fin.succ=matrixAt A z := by
  apply Matrix.ext; intro i j
  simp [matrixAt,pad]

theorem two_corners {n : ℕ} (A : Fields n) (V : Mat n ℂ) :
    kernel (pad A) (marker n) (inside V)=cap A V := by
  apply MvPolynomial.funext; intro z
  rw [evaluated,lower_jet,lower_pencil,lower,D4CollectiveColorJet.evaluated]

theorem sample_kernel {d : ℕ} (m : Weight d) :
    kernel (pad (pad (DibaryonDeterminant.sample m))) (marker (d+1)) (inside (marker d))=
      monomial m.1 1 := by
  rw [two_corners,D4CollectiveColorJet.sampled]

def sample {d : ℕ} (i j : F) (m : Weight d) : Ins d :=
  (pad (pad (DibaryonDeterminant.sample m)),fun u=>if u=i then marker (d+1) else 0,
    fun v=>if v=j then inside (marker d) else 0)

def measure (d : ℕ) (a : Tensor d) (Y : Ins d) : ℂ :=
  ∑ i,∑ j,pair (a i j).1 (kernel Y.1 (Y.2.1 i) (Y.2.2 j))

theorem measured {d : ℕ} (a : Tensor d) (i j : F) (m : Weight d) :
    measure d a (sample i j m)=mass m.1*(a i j).1.coeff m.1 := by
  classical
  unfold measure
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [sample,ite_true,sample_kernel,D4CollectiveApolar.symmetric (a i j).1,
        D4CollectiveApolar.monomial_left,mul_one]
    · intro b _ diff
      simp [sample,diff,kernel_zero,D4CollectiveApolar.symmetric (a i b).1,D4CollectiveApolar.zero_left]
    · simp
  · intro k _ diff
    apply Finset.sum_eq_zero; intro l _
    simp [sample,diff,zero_kernel,D4CollectiveApolar.symmetric (a k l).1,D4CollectiveApolar.zero_left]
  · simp

def observe (d : ℕ) : Tensor d →ₗ[ℂ] (Ins d→ℂ) where
  toFun:=measure d
  map_add' a b:=by
    funext Y; simp [measure,D4CollectiveApolar.add_left,Finset.sum_add_distrib]
  map_smul' c a:=by
    funext Y; simp [measure,MvPolynomial.smul_eq_C_mul,D4CollectiveApolar.scalar_left,Finset.mul_sum]

theorem injective (d : ℕ) : Function.Injective (observe d) := by
  intro a b h; funext i j; apply Subtype.ext; apply MvPolynomial.ext; intro m
  by_cases hm : m.degree=d
  · let w : Weight d:=⟨m,hm⟩
    have Z:=congrFun h (sample i j w)
    change measure d a (sample i j w)=measure d b (sample i j w) at Z
    rw [measured,measured] at Z
    exact mul_left_cancel₀ (D4CollectiveColorOperators.factorial_ne m) Z
  · have zero (s : H d) : s.1.coeff m=0 := by
      by_contra nz; exact hm (by rw [Finsupp.degree_eq_weight_one]; exact s.2 nz)
    rw [zero,zero]

theorem switched (d : ℕ) (a : Tensor d) (Y : Ins d) :
    measure d a (Y.1,Y.2.2,Y.2.1)=measure d (fun i j=>a j i) Y := by
  unfold measure; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [kernel_sym]

end AdS4CFT3.D4CollectiveColorBilinear
#print axioms AdS4CFT3.D4CollectiveColorBilinear.mixed_field_derivative
#print axioms AdS4CFT3.D4CollectiveColorBilinear.injective
