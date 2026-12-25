import AdS4CFT3.MellinOddKKCenteredBetaConvolution
import AdS4CFT3.MellinOddKKCollinearDirectIncoming
import AdS4CFT3.MellinOddKKDirichletNodeFunctional
/-!
# Even centered moment of the actual finite symmetric beta rule

The preceding exact two-step alternating rising convolution gives
the odd zero and even moment formula of (2t−1)^n. Only the
physical algebraic finite rule is used to measure this polynomial;
the moment is not introduced as a separate probabilistic axiom.
-/
namespace AdS4CFT3.MellinOddKKCenteredBetaMoments
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKCenteredBetaConvolution (w sum second)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKDirichletNodeFunctional (rule node B mixed)
noncomputable section

theorem one_poch (n:ℕ):poch 1 n=(n.factorial:ℚ):=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>rw [poch,ih,Nat.factorial_succ];push_cast;ring

theorem even (z:ℚ) (m:ℕ):
    sum z (2*m)=((2*m).factorial:ℚ)/m.factorial*poch z m:=by
  induction m with
  | zero=>norm_num [sum,w,poch]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,second,ih,poch,
      show (2*m+2)=(2*m+1)+1 by omega,Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m),Nat.factorial_succ m]
    push_cast
    field_simp (disch:=positivity) <;> ring

theorem odd (z:ℚ) (m:ℕ):sum z (2*m+1)=0:=by
  induction m with
  | zero=>norm_num [sum,w,poch,sum_range_succ]
  | succ m ih=>rw [show 2*(m+1)+1=(2*m+1)+2 by omega,second,ih,mul_zero]

theorem half_factorial (m:ℕ):((2*m).factorial:ℚ)/m.factorial=4^m*poch (1/2) m:=by
  have T:=MellinOddKKCollinearDirectIncoming.duplicate (1/2) m
  norm_num only [show 2*(1/2:ℚ)=1 by norm_num,show (1/2:ℚ)+1/2=1 by norm_num] at T
  simp only [one_poch] at T
  rw [T]
  field_simp (disch:=positivity)

theorem centered_rule {z:ℚ} (hz:0<z) (N n:ℕ) (H:n≤N):
    rule N z z (fun i=>(1-2*node i)^n)=sum z n/poch (2*z) n:=by
  have F:(fun i=>(1-2*node i)^n)=
      ∑k∈range (n+1),((-1:ℚ)^k*(n.choose k:ℚ)) •
        (fun i=>node i^k*(1-node i)^(n-k)):=by
    funext i
    rw [show 1-2*node i= (-1:ℚ)*node i+(1-node i) by ring,add_pow]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
    apply sum_congr rfl;intro k hk;ring
  rw [F,map_sum,show sum z n/poch (2*z) n=(∑k∈range (n+1),w z n k)/poch (2*z) n by rfl,
    Finset.sum_div]
  apply sum_congr rfl;intro k hk
  have K:k≤n:=by have:=mem_range.mp hk;omega
  rw [map_smul,mixed (by linarith) N k (n-k) (by omega),smul_eq_mul]
  unfold B w
  rw [Nat.add_sub_of_le K,show z+z=2*z by ring]
  ring

theorem even_moment {z:ℚ} (hz:0<z) (N m:ℕ) (H:2*m≤N):
    rule N z z (fun i=>(1-2*node i)^(2*m))=
      poch (1/2) m/poch (z+1/2) m:=by
  rw [centered_rule hz N (2*m) H,even,half_factorial,MellinOddKKCollinearDirectIncoming.duplicate]
  have Q:poch z m≠0:=(positive hz _).ne'
  have V:(4:ℚ)^m≠0:=by positivity
  field_simp [Q,V] <;> ring

theorem odd_moment {z:ℚ} (hz:0<z) (N m:ℕ) (H:2*m+1≤N):
    rule N z z (fun i=>(1-2*node i)^(2*m+1))=0:=by
  rw [centered_rule hz N (2*m+1) H,odd,zero_div]

#print axioms even_moment
#print axioms odd_moment
end
end AdS4CFT3.MellinOddKKCenteredBetaMoments
