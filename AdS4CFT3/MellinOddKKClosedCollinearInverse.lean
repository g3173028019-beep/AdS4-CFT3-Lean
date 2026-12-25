import AdS4CFT3.MellinOddKKPhysicalCollinearKernel
import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-!
# Closed inverse of the actual unit-diagonal collinear kernel

The normalized physical leading columns have coefficients
K_A(j,n)=(A+j)_(n−j)^2/[(n−j)!(2A+2j)_(n−j)].
The inverse is not obtained by evaluating an infinite matrix:
its proposed entries reduce, after exact composition at each
finite level N, to the N-th Newton difference of a degree N−1
rising polynomial. This gives a uniform spin projector that will
also act on the newly proved finite descendant collinear expansion.
-/
namespace AdS4CFT3.MellinOddKKClosedCollinearInverse
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKChargeReadout (newton₀)
open MellinOddKKBarnesNewtonCoordinates (other_coordinate opposite)
noncomputable section

def dual (A:ℚ) (i n:ℕ):ℚ:=
  if i≤n then (-1:ℚ)^(n-i)*poch (A+i) (n-i)^2/
    ((n-i).factorial*poch (2*A+i+n-1) (n-i)) else 0

def scalar (A:ℚ) (j N:ℕ):ℚ:=poch (A+j) N^2/
  (N.factorial*poch (2*(A+j)) (2*N-1))

theorem normalization {A:ℚ} (hA:1/2<A) (j N i:ℕ) (N0:0<N) (I:i≤N):
    dual A (j+i) (j+N)*kernel A j (j+i)=
      scalar A j N*((-1:ℚ)^(N-i)*(N.choose i:ℚ)*poch (2*(A+j)+i) (N-1)):=by
  let a:=A+j;let B:=2*a
  have A0:0<a:=by unfold a;positivity
  have B0:0<B:=by unfold B;positivity
  have H:poch a i*poch (a+i) (N-i)=poch a N:=by
    rw [←append,Nat.add_sub_of_le I]
  have G:poch B (2*N-1)=poch B i*poch (B+i) (N-1)*
      poch (B+i+((N-1:ℕ):ℚ)) (N-i):=by
    rw [←append,←show B+((i+(N-1):ℕ):ℚ)=B+i+((N-1:ℕ):ℚ) by push_cast;ring]
    rw [←append,show i+(N-1)+(N-i)=2*N-1 by omega]
  have C:((N.choose i:ℕ):ℚ)*(i.factorial:ℚ)*((N-i).factorial:ℚ)=N.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial I
  unfold dual kernel scalar;rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [show j+N-(j+i)=N-i by omega,show j+i-j=i by omega]
  push_cast
  rw [show 2*A+(j+i)+(j+N)-1=B+i+((N-1:ℕ):ℚ) by
    unfold B a;rw [Nat.cast_sub (by omega:1≤N)];push_cast;ring,
    show A+(j+i)=a+i by unfold a;ring]
  change (-1:ℚ)^(N-i)*poch (a+i) (N-i)^2/
      (((N-i).factorial:ℚ)*poch (B+i+↑(N-1)) (N-i))*
    (poch a i^2/((i.factorial:ℚ)*poch B i))=
      poch a N^2/((N.factorial:ℚ)*poch B (2*N-1))*
        ((-1:ℚ)^(N-i)*(N.choose i:ℚ)*poch (B+i) (N-1))
  have C2:(N.choose i:ℚ)=N.factorial/((i.factorial:ℚ)*(N-i).factorial):=
    (eq_div_iff (by positivity)).mpr (by linear_combination C)
  rw [←H,G,C2]
  have H₁:poch B i≠0:=(positive B0 _).ne'
  have H₂:poch (B+i+↑(N-1)) (N-i)≠0:=(positive (by positivity) _).ne'
  have H₃:poch (B+i) (N-1)≠0:=(positive (by positivity) _).ne'
  field_simp [H₁,H₂,H₃] <;> ring

theorem signed_difference (B:ℚ) {N:ℕ} (N0:0<N):
    ∑i∈range (N+1),(-1:ℚ)^(N-i)*(N.choose i:ℚ)*poch (B+i) (N-1)=0:=by
  have O:=other_coordinate B (N-1) N
  unfold opposite at O
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,zero_mul] at O
  unfold newton₀ at O
  have F:(∑i∈range (N+1),(-1:ℚ)^i*(N.choose i:ℚ)*poch (B+i) (N-1))=0:=
    (div_eq_zero_iff.mp O).resolve_right (by positivity)
  calc
    _=(-1:ℚ)^N*(∑i∈range (N+1),(-1:ℚ)^i*(N.choose i:ℚ)*poch (B+i) (N-1)):=by
      rw [mul_sum];apply sum_congr rfl;intro i hi
      have I:=mem_range.mp hi
      have S:(-1:ℚ)^N=(-1)^(N-i)*(-1)^i:=by
        conv_lhs=>rw [show N=(N-i)+i by omega,pow_add]
      rw [S]
      have V:(-1:ℚ)^i*(-1)^i=1:=by rw [←mul_pow];norm_num
      linear_combination (norm:=ring) -((-1:ℚ)^(N-i)*(N.choose i:ℚ)*poch (B+i) (N-1))*V
    _=_:=by rw [F,mul_zero]

theorem orthogonal {A:ℚ} (hA:1/2<A) (j N:ℕ):
    ∑i∈range (N+1),dual A (j+i) (j+N)*kernel A j (j+i)=if N=0 then 1 else 0:=by
  cases N with
  | zero=>simp [dual,kernel,poch]
  | succ N=>
    rw [ite_eq_right (by omega)]
    rw [sum_congr rfl (fun i hi=>normalization hA j (N+1) i (by omega) (by have:=mem_range.mp hi;omega)),←mul_sum]
    rw [signed_difference _ (by omega),mul_zero]

#print axioms orthogonal
end
end AdS4CFT3.MellinOddKKClosedCollinearInverse
