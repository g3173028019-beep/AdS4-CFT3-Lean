import AdS4CFT3.MellinOddKKPhysicalCollinearKernel
/-!
# Recover the true leading Ward row from the collinear inverse

The finite unit-triangular transform reconstructs its input jets
from their projected primary coefficients. On a crossing-symmetric
source the odd coefficients vanish. Subtracting the remaining true
collinear blocks then gives exactly the recursion used by the
archived Mellin Ward solver, with its absolute external Ward head.
-/
namespace AdS4CFT3.MellinOddKKCollinearSourceRecovery
open Finset
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKChargeReadout (spectrum source₀ head₀ block₀ a₀)
noncomputable section

def expand (A:ℚ) (f:ℕ→ℚ) (n:ℕ):ℚ:=∑j∈range (n+1),f j*kernel A j n

theorem head (A:ℚ) (n:ℕ):kernel A n n=1:=by simp [kernel,MellinOddKKCompositionQuadrature.poch]

def solve (A:ℚ) (s:ℕ→ℚ) (n:ℕ):ℚ:=
  s n-∑j:Fin n,solve A s j.val*kernel A j.val n
termination_by n
decreasing_by exact j.isLt

theorem right_inverse (A:ℚ) (s:ℕ→ℚ):expand A (solve A s)=s:=by
  funext n;rw [expand,sum_range_succ,head,mul_one]
  have row:solve A s n=s n-∑j:Fin n,solve A s j.val*kernel A j.val n:=by rw [solve]
  rw [row,Fin.sum_univ_eq_sum_range (fun j=>solve A s j*kernel A j n)];ring

theorem recover (A:ℚ) (inverse:(ℕ→ℚ)→ℕ→ℚ)
    (left:∀f,inverse (expand A f)=f) (s:ℕ→ℚ):expand A (inverse s)=s:=by
  have H:=left (solve A s)
  rw [right_inverse] at H;rw [H,right_inverse]

theorem only_even (f:ℕ→ℚ) (odd:∀k,f (2*k+1)=0) (l:ℕ):
    ∑j∈range (2*l+1),f j=∑j∈range (l+1),f (2*j):=by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [show 2*(l+1)+1=(2*l+1)+1+1 by omega,sum_range_succ,sum_range_succ,odd,add_zero,ih,
      show 2*l+1+1=2*(l+1) by omega,(sum_range_succ (fun j=>f (2*j)) (l+1))]

theorem actual_row (p:ℚ) (f:ℕ→ℚ) (odd:∀j,f (2*j+1)=0)
    (physical:∀ j n,block₀ p 0 j 0 n=head₀ p 0 j*kernel (a₀ p) j n)
    (H:∀j,head₀ p 0 (2*j)≠0) (jets:expand (a₀ p) f=source₀ p 0) (l:ℕ):
    spectrum p 0 l=f (2*l)/head₀ p 0 (2*l):=by
  induction l using Nat.strong_induction_on with
  | ind l lower=>
    have X:=congrFun jets (2*l)
    unfold expand at X
    rw [only_even _ (fun j=>by rw [odd j,zero_mul]),sum_range_succ,head,mul_one] at X
    rw [MellinOddKKChargeReadout.spectrum]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j=>MellinOddKKChargeReadout.spectrum p 0 j*block₀ p 0 (2*j) 0 (2*l))]
    have E:∑j∈range l,spectrum p 0 j*block₀ p 0 (2*j) 0 (2*l)=
        ∑j∈range l,f (2*j)*kernel (a₀ p) (2*j) (2*l):=by
      apply sum_congr rfl;intro j hj;rw [lower j (mem_range.mp hj),physical]
      field_simp [H j]
    rw [E,←X];ring

#print axioms recover
#print axioms actual_row
end
end AdS4CFT3.MellinOddKKCollinearSourceRecovery
