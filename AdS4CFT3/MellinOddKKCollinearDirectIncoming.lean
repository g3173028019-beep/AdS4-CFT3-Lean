import AdS4CFT3.MellinOddKKCollinearSourceRecovery
import AdS4CFT3.MellinOddKKLeadingBarnesSource
/-!
# Direct analytic triangular expansion of the actual incoming threshold source

At d=3 the duplication identity 4^j(A)_j(A+1/2)_j=(2A)_{2j}
cancels the j-dependent gamma normalization of the leading conformal
block. Each remaining reciprocal-factorial term admits an elementary
antidifference. This proves the entire incoming expansion for every
regular rational weight, with no interpolation from integer charges
and no use of a previously fitted primary.
-/
namespace AdS4CFT3.MellinOddKKCollinearDirectIncoming
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCollinearSourceRecovery (expand)
open MellinOddKKLeadingBarnesSource (incoming)
noncomputable section

private theorem next (x:ℚ) (n:ℕ):poch x (n+1)=(x+n)*poch x n:=rfl

def weight (A:ℚ) (j:ℕ):ℚ:=poch A j/(4^j*poch (A+1/2) j)
def signed (A:ℚ) (j:ℕ):ℚ:=(-1:ℚ)^j*weight A j

theorem duplicate (A:ℚ) (j:ℕ):poch (2*A) (2*j)=4^j*poch A j*poch (A+1/2) j:=by
  induction j with
  | zero=>simp [poch]
  | succ j ih=>
    rw [show 2*(j+1)=(2*j+1)+1 by omega,next _ (2*j+1),next _ (2*j),ih,
      next A j,next (A+1/2) j,pow_succ]
    push_cast;ring

def term (A:ℚ) (n j:ℕ):ℚ:=(-1:ℚ)^j/((n-j).factorial*poch (2*A) (n+j))

theorem component {A:ℚ} (ha:1/2<A) (n j:ℕ) (hj:j≤n):
    signed A j*kernel A j n=poch A n^2*term A n j:=by
  have J:poch A j≠0:=(positive (by linarith) _).ne'
  have T:poch (A+1/2) j≠0:=(positive (by linarith) _).ne'
  have H:poch A n=poch A j*poch (A+j) (n-j):=by rw [←append,Nat.add_sub_of_le hj]
  have B:poch (2*A) (n+j)=4^j*poch A j*poch (A+1/2) j*poch (2*(A+j)) (n-j):=by
    rw [←duplicate,show 2*(A+j)=2*A+((2*j:ℕ):ℚ) by push_cast;ring,←append]
    congr 1;omega
  rw [signed,weight,kernel,if_pos hj,term,H,B]
  field_simp [J,T] <;> ring

def flux (A:ℚ) (n j:ℕ):ℚ:=
  if j≤n then term A n j*(2*A+n+j-1)/(2*A+2*n-1) else 0

theorem step {A:ℚ} (h:1/2<A) (n j:ℕ) (H:j≤n):
    term A n j=flux A n j-flux A n (j+1):=by
  have N:0<2*A+2*(n:ℚ)-1:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  rw [flux,if_pos H]
  by_cases q:j=n
  · subst j;rw [flux,if_neg (by omega),sub_zero,show 2*A+n+n-1=2*A+2*n-1 by ring]
    exact (mul_div_cancel_right₀ _ N.ne').symm
  · have fj:0<((n-j:ℕ):ℚ):=by exact_mod_cast (show 0<n-j by omega)
    have E:(n-j).factorial=(n-j)*(n-(j+1)).factorial:=by
      conv_lhs => rw [show n-j=n-(j+1)+1 by omega,Nat.factorial_succ]
      congr 1;omega
    have P:0<2*A+(n:ℚ)+j:=by linarith [Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) j]
    have K:poch (2*A) (n+j)≠0:=(positive (by linarith) _).ne'
    have nextTerm:(2*A+n+j)*term A n (j+1)= -((n:ℚ)-j)*term A n j:=by
      unfold term;rw [E,pow_succ,show n+(j+1)=(n+j)+1 by omega,next]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub H]
      rw [show 2*A+((n:ℚ)+j)=2*A+n+j by ring]
      have fj':(n:ℚ)-j≠0:=sub_ne_zero.mpr (by exact_mod_cast Ne.symm q)
      field_simp [P.ne',K,fj',show ((n-(j+1)).factorial:ℚ)≠0 by positivity] <;> ring
    rw [flux,if_pos (by omega),←sub_div,eq_div_iff N.ne',
      show 2*A+n+((j+1:ℕ):ℚ)-1=2*A+n+j by push_cast;ring,
      mul_comm (term A n (j+1)) _,nextTerm];ring

theorem antidifference {A:ℚ} (h:1/2<A) (n:ℕ):
    (∑j∈range (n+1),term A n j)=
      (2*A+n-1)/(n.factorial*poch (2*A) n*(2*A+2*n-1)):=by
  have F:∀j∈range (n+1),term A n j=flux A n j-flux A n (j+1):=fun j hj=>
    step h n j (by have:=mem_range.mp hj;omega)
  rw [sum_congr rfl F,Finset.sum_range_sub']
  simp only [flux,if_neg (by omega:¬n+1≤n),if_pos (Nat.zero_le n),sub_zero,term,Nat.sub_zero,
    Nat.add_zero,Nat.cast_zero,add_zero,pow_zero,div_eq_mul_inv,mul_inv_rev];ring

theorem jets {A:ℚ} (h:1/2<A):expand A (signed A)=incoming (A-1/2) A:=by
  funext n;unfold expand
  rw [sum_congr rfl (fun j hj=>component h n j (by have:=mem_range.mp hj;omega)),←mul_sum,antidifference h]
  have Q:(2*A+n-1)*poch (2*A-1) n=(2*A-1)*poch (2*A) n:=by
    have e:=append (2*A-1) 1 n
    rw [Nat.add_comm 1 n,next _ n,Nat.cast_one,show 2*A-1+1=2*A by ring] at e
    simp only [poch,Nat.cast_zero,add_zero,mul_one] at e
    linear_combination e
  unfold incoming;rw [show 2*(A-1/2)=2*A-1 by ring]
  have Z:poch (2*A) n≠0:=(positive (by linarith) _).ne'
  have K:poch (2*A-1) n≠0:=(positive (by linarith) _).ne'
  have R:(2*A+n-1)/poch (2*A) n=(2*A-1)/poch (2*A-1) n:=(div_eq_div_iff Z K).mpr Q
  calc
    _ = ((2*A+n-1)/poch (2*A) n)*(poch A n^2/(n.factorial*(2*(A-1/2+n)))) := by
      rw [show 2*A+2*(n:ℚ)-1=2*(A-1/2+n) by ring]
      simp only [div_eq_mul_inv,mul_inv_rev];ring
    _ = _ := by rw [R];simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms jets
end
end AdS4CFT3.MellinOddKKCollinearDirectIncoming
