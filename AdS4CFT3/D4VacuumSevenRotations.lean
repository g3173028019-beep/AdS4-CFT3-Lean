import AdS4CFT3.D4VacuumSevenYangMills

/-! # Real orthogonal flavor rotations of the derived Higgs potential

The Yukawa, kinetic and monopole sectors are not used. At this
bosonic order the actual seven-real-scalar quartic is invariant
under every real orthogonal rotation, not just permutations: test
the full two-index commutator tensor with an arbitrary orthogonal
matrix and use Parseval on each index. This symmetry need not
preserve the original sextic term at finite displacement. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSevenRotations
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumEnhancedCommutators (comm)
open D4VacuumSevenYangMills (Direction yangMills sq)
open Matrix
section General
variable {I : Type*} [Fintype I] [DecidableEq I]
def Ortho (R : I→I→ℝ) : Prop :=
  ∀ i j,(∑ a,R a i*R a j)=if i=j then 1 else 0

theorem dot_isometry {R : I→I→ℝ} (h : Ortho R) (x y : I→ℝ) :
    (∑ a,(∑ i,R a i*x i)*(∑ j,R a j*y j))=∑ i,x i*y i := by
  calc
    _ = ∑ a,∑ i,∑ j,(R a i*R a j)*(x i*y j):=by
      apply Finset.sum_congr rfl;intro a _
      rw [Finset.sum_mul];simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
    _ = ∑ i,∑ j,(∑ a,R a i*R a j)*(x i*y j):=by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm];simp only [Finset.sum_mul]
    _ = _:=by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_eq_single i]
      · simp [h i i]
      · intro j _ ne;simp [h i j,Ne.symm ne]
      · simp

theorem complex_isometry {R : I→I→ℝ} (h : Ortho R) (x : I→ℂ) :
    (∑ a,Complex.normSq (∑ i,(R a i:ℂ)*x i))=∑ i,Complex.normSq (x i) := by
  simp only [Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,Finset.sum_add_distrib]
  rw [dot_isometry h,dot_isometry h]

def mix {n : ℕ} (R : I→I→ℝ) (X : I→ColorMatrix n) (a:I) := ∑ i,(R a i:ℂ) • X i

theorem mix_entry {n : ℕ} (R : I→I→ℝ) (X : I→ColorMatrix n) (a:I) (p q:Fin n) :
    mix R X a p q=∑ i,(R a i:ℂ)*X i p q := by simp [mix,Matrix.sum_apply,smul_eq_mul]

theorem matrix_isometry {n : ℕ} {R : I→I→ℝ} (h : Ortho R) (X : I→ColorMatrix n) :
    (∑ a,hilbertSchmidtSq (mix R X a))=∑ i,hilbertSchmidtSq (X i) := by
  have swap (F : I→Fin n→Fin n→ℝ) : (∑ a,∑ p,∑ q,F a p q)=∑ p,∑ q,∑ a,F a p q:=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]
  simp only [hilbertSchmidtSq,mix_entry];rw [swap,swap (fun i p q=>Complex.normSq (X i p q))]
  simp only [complex_isometry h]

theorem hermitian_mix {n : ℕ} (R : I→I→ℝ) {X : I→ColorMatrix n} (H:∀ i,star (X i)=X i) (a:I) :
    star (mix R X a)=mix R X a := by simp [mix,star_smul,H]

theorem mix_left {n : ℕ} (R : I→I→ℝ) (X : I→ColorMatrix n) (A : ColorMatrix n) (a:I) :
    comm (mix R X a) A=mix R (fun i=>comm (X i) A) a := by
  simp only [D4VacuumEnhancedCommutators.comm,mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_sub,Finset.sum_sub_distrib]

theorem mix_right {n : ℕ} (R : I→I→ℝ) (X : I→ColorMatrix n) (A : ColorMatrix n) (a:I) :
    comm A (mix R X a)=mix R (fun i=>comm A (X i)) a := by
  simp only [D4VacuumEnhancedCommutators.comm,mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_sub,Finset.sum_sub_distrib]

theorem lift_right {n : ℕ} {R : I→I→ℝ} (h : Ortho R) (X : I→ColorMatrix n) (A : ColorMatrix n) :
    (∑ a,sq A (mix R X a))=∑ i,sq A (X i) := by
  simp only [D4VacuumSevenYangMills.sq,mix_right];apply matrix_isometry h
theorem lift_left {n : ℕ} {R : I→I→ℝ} (h : Ortho R) (X : I→ColorMatrix n) (A : ColorMatrix n) :
    (∑ a,sq (mix R X a) A)=∑ i,sq (X i) A := by
  simp only [D4VacuumSevenYangMills.sq,mix_left];apply matrix_isometry h

end General

theorem orthogonal_yangMills {n : ℕ} {R : Direction→Direction→ℝ} (h : Ortho R)
    (X : Direction→ColorMatrix n) :
    yangMills (mix R X)=yangMills X := by
  simp only [yangMills,lift_right h]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j=>sq (X i) (X j))]
  simp only [lift_left h]

end AdS4CFT3.D4VacuumSevenRotations
#print axioms AdS4CFT3.D4VacuumSevenRotations.orthogonal_yangMills
