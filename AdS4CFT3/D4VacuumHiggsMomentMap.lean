import AdS4CFT3.D4VacuumEnhancedQuarticAction
import AdS4CFT3.D4VacuumBiunitaryHessian

/-! # Exact D/F-term identity at an enhanced finite-N vacuum

A polarized Hilbert--Schmidt commutator identity converts the
indefinite trace subtraction in the raw 2Υ formula into the
standard positive moment-map term. The identity uses cyclicity
of the finite color trace, not commutativity of the fields.
It holds for two completely arbitrary complex matrices. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsMomentMap
open Matrix
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Field)
open D4VacuumEnhancedCommutators (comm axis)
open D4VacuumEnhancedQuarticAction
open D4VacuumFlatDirectionOrders (quartic)
def word {n : ℕ} (A B C D : ColorMatrix n) := (A*B*C*D).trace

theorem rotation {n : ℕ} (A B C D : ColorMatrix n) : word A B C D=word D A B C := by
  rw [word,Matrix.trace_mul_comm,word];simp only [mul_assoc]

theorem rotationTwo {n : ℕ} (A B C D : ColorMatrix n) : word A B C D=word C D A B :=
  (rotation A B C D).trans (rotation D A B C)
theorem rotationThree {n : ℕ} (A B C D : ColorMatrix n) : word A B C D=word B C D A :=
  (rotationTwo A B C D).trans (rotation C D A B)

theorem norm_comm {n : ℕ} (A B : ColorMatrix n) :
    (hilbertSchmidtSq (comm A B):ℂ)=
      word A B (star B) (star A)-word A B (star A) (star B)-
      word B A (star B) (star A)+word B A (star A) (star B) := by
  rw [D4VacuumBiunitaryHessian.hs_trace]
  simp only [D4VacuumEnhancedCommutators.comm,star_sub,star_mul,sub_mul,mul_sub,Matrix.trace_sub,word,mul_assoc];ring

def mu {n : ℕ} (A : ColorMatrix n) := comm (star A) A
theorem self_mu {n : ℕ} (A : ColorMatrix n) : star (mu A)=mu A := by simp [mu,D4VacuumEnhancedCommutators.comm]

theorem moment_product {n : ℕ} (A B : ColorMatrix n) :
    (mu A*mu B).trace=word (star A) A (star B) B-word (star A) A B (star B)-
      word A (star A) (star B) B+word A (star A) B (star B) := by
  simp only [mu,D4VacuumEnhancedCommutators.comm,sub_mul,mul_sub,Matrix.trace_sub,word,mul_assoc];ring

/-- Local trace identity before summing over flavors. The rightmost
term is real but need not be nonnegative for unequal A,B. -/
theorem bochner {n : ℕ} (A B : ColorMatrix n) :
    (hilbertSchmidtSq (comm (star A) B):ℂ)=
    (hilbertSchmidtSq (comm A B):ℂ)+(mu A*mu B).trace := by
  simp only [norm_comm,moment_product,star_star,rotation,rotationTwo,rotationThree];ring

theorem momentTrace {n : ℕ} {I : Type*} [Fintype I] (X : I→ColorMatrix n) :
    (hilbertSchmidtSq (∑ i,mu (X i)):ℂ)=∑ i,∑ j,(mu (X i)*mu (X j)).trace := by
  rw [D4VacuumBiunitaryHessian.hs_trace]
  simp only [star_sum,self_mu,Finset.sum_mul,Matrix.trace_sum]
  simp only [Finset.mul_sum,Matrix.trace_sum]

theorem sum_bochner {n : ℕ} {I : Type*} [Fintype I] (X : I→ColorMatrix n) :
    (∑ i,∑ j,hilbertSchmidtSq (comm (star (X i)) (X j)))=
    (∑ i,∑ j,hilbertSchmidtSq (comm (X i) (X j)))+hilbertSchmidtSq (∑ i,mu (X i)) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_add,momentTrace,bochner,Finset.sum_add_distrib]

theorem energy_decompose {n : ℕ} (Z : Field n) :
    mixedEnergy Z=holEnergy Z+hilbertSchmidtSq (moment Z) :=
  sum_bochner (fun i:J=>Z i.succ)

/-- Off-shell Higgs expansion in manifestly positive complex
Yang--Mills variables. The holomorphic sum is over ordered pairs. -/
theorem positive_action {n : ℕ} (Z : Field n) :
    quartic (axis n) Z=12*holEnergy Z+6*radialEnergy Z+6*hilbertSchmidtSq (moment Z) := by
  rw [off_shell,energy_decompose];ring

end AdS4CFT3.D4VacuumHiggsMomentMap
#print axioms AdS4CFT3.D4VacuumHiggsMomentMap.bochner
#print axioms AdS4CFT3.D4VacuumHiggsMomentMap.positive_action
