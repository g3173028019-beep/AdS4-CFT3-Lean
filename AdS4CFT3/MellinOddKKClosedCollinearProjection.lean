import AdS4CFT3.MellinOddKKClosedCollinearInverse
/-!
# Exact finite all-spin projection in one formula

The closed inverse triangular entries now act on arbitrary angular
Taylor data, not merely on a proposed spectrum. The projection
extracts a single physical collinear spin in finitely many terms.
The proof includes the upper triangular zeros, all endpoints and
both orders of the finite angular sum.
-/
namespace AdS4CFT3.MellinOddKKClosedCollinearProjection
open Finset
open MellinOddKKClosedCollinearInverse (dual orthogonal)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCompositionQuadrature (prune)
noncomputable section

def project (A:ℚ) (f:ℕ→ℚ) (n:ℕ):ℚ:=
  ∑i∈range (n+1),dual A i n*f i

theorem one {A:ℚ} (hA:1/2<A) (j n:ℕ):
    project A (kernel A j) n=if j=n then 1 else 0:=by
  unfold project
  by_cases J:j≤n
  · obtain ⟨N,rfl⟩:=Nat.exists_eq_add_of_le J
    rw [show j+N+1=j+(N+1) by omega,sum_range_add]
    rw [sum_eq_zero,zero_add,orthogonal hA]
    · by_cases H:N=0
      · subst N;simp
      · rw [ite_eq_right H,ite_eq_right (show j≠j+N by omega)]
    · intro i hi
      have H:¬ j ≤ i:=by have:=mem_range.mp hi;omega
      simp [kernel,H]
  · rw [ite_eq_right (show j≠n by omega)]
    apply sum_eq_zero;intro i hi
    have H:¬ j ≤ i:=by have:=mem_range.mp hi;omega
    simp [kernel,H]

theorem inverse {A:ℚ} (hA:1/2<A) (f:ℕ→ℚ) (n:ℕ):
    project A (fun i=>∑j∈range (i+1),f j*kernel A j i) n=f n:=by
  have extend (i:ℕ) (I:i≤n):
      (∑j∈range (i+1),f j*kernel A j i)=∑j∈range (n+1),f j*kernel A j i:=by
    symm;apply prune _ I
    intro j hj _
    simp [kernel,show ¬ j ≤ i by omega]
  unfold project
  simp only
  calc
    _=∑i∈range (n+1),∑j∈range (n+1),f j*(dual A i n*kernel A j i):=by
      apply sum_congr rfl;intro i hi
      rw [extend i (by have:=mem_range.mp hi;omega),mul_sum]
      apply sum_congr rfl;intro j hj;ring
    _=∑j∈range (n+1),f j*project A (kernel A j) n:=by
      rw [sum_comm];unfold project;rw [sum_congr rfl (fun j _=>(mul_sum ..).symm)]
    _=_:=by simp [one hA,mul_ite]

theorem linear (A c:ℚ) (f:ℕ→ℚ) (n:ℕ):
    project A (fun i=>c*f i) n=c*project A f n:=by
  unfold project;rw [mul_sum];apply sum_congr rfl;intro i hi;ring

theorem finite_sum {I:Type*} (A:ℚ) (s:Finset I) (f:I→ℕ→ℚ) (n:ℕ):
    project A (fun i=>∑x∈s,f x i) n=∑x∈s,project A (f x) n:=by
  unfold project;simp only [mul_sum];rw [sum_comm]

theorem finite_congr (A:ℚ) (f g:ℕ→ℚ) (n:ℕ) (H:∀i≤n,f i=g i):
    project A f n=project A g n:=by
  unfold project;apply sum_congr rfl;intro i hi;rw [H i (by have:=mem_range.mp hi;omega)]

#print axioms inverse
end
end AdS4CFT3.MellinOddKKClosedCollinearProjection
