import AdS4CFT3.MellinEvenKKConvolution
/-! # Arbitrary central-factorial moments of the symmetric KK convolution

A beta-binomial transport equation closes on two adjacent central
factorials at every order. This is a finite-radius identity, before any
limit, for arbitrary degree and any nonnegative integral spectral shell. -/
namespace AdS4CFT3.MellinKKCentral
open Finset MellinEvenKKConvolution
noncomputable section
def P : ℕ→ℚ→ℚ
  | 0,_=>1
  | j+1,z=>P j z*(z^2-(j:ℚ)^2)
theorem Ps (j:ℕ)(z:ℚ):P (j+1) z=P j z*(z^2-(j:ℚ)^2):=rfl
theorem even (j:ℕ)(z:ℚ):P j (-z)=P j z:=by
  induction j with
  | zero=>rfl
  | succ j ih=>simp only [P,ih,neg_sq]
theorem plus (j:ℕ)(z:ℚ):
    z*P (j+1) (z+1)=(z+1)*(z+j)*(z+j+1)*P j z:=by
  induction j with
  | zero=>simp [P];ring
  | succ j ih=>
    change z*(P (j+1) (z+1)*((z+1)^2-((j+1:ℕ):ℚ)^2))=_
    rw [←mul_assoc,ih,Ps j z];push_cast;ring
theorem minus (j:ℕ)(z:ℚ):
    z*P (j+1) (z-1)=(z-1)*(z-j)*(z-j-1)*P j z:=by
  have h:=plus j (-z);rw [show -z+1= -(z-1) by ring,even,even] at h
  linear_combination -h
theorem p0 (j:ℕ):P (j+1) 0=0:=by
  induction j with
  | zero=>norm_num [P]
  | succ j ih=>rw [Ps (j+1),ih,zero_mul]
theorem p1 (j:ℕ):P (j+2) 1=0:=by
  induction j with
  | zero=>norm_num [P]
  | succ j ih=>rw [Ps (j+2),ih,zero_mul]
def edge (j:ℕ)(s:ℚ):ℚ:=((j:ℚ)+1)*(2*j+1)*(s+j+3)
theorem step (j:ℕ)(s z:ℚ):
    (s+z+3)/2*P (j+1) (z+1)+(s-z+3)/2*P (j+1) (z-1)=
    (s+2*j+5)*P (j+1) z+edge j s*P j z:=by
  by_cases h:z=0
  · subst z;cases j with
    | zero=>norm_num [P,edge] <;>ring
    | succ j=>simp only [zero_add,zero_sub,even,p1,p0,mul_zero,add_zero]
  · apply mul_left_cancel₀ (a:=z) h
    rw [Ps j z];unfold edge
    linear_combination (s+z+3)/2*plus j z+(s-z+3)/2*minus j z
def M (j N:ℕ):ℚ:=∑k∈antidiagonal N,H k.1*H k.2*P j ((k.1:ℚ)-k.2)
theorem initial (N:ℕ):M 0 N=((N:ℚ)+1)*(N+2)/8:=by
  exact MellinEvenKKConvolution.exact_sum N 0
theorem transport (j N:ℕ):
    ((N:ℚ)+1)*M (j+1) (N+1)=((N:ℚ)+2*j+5)*M (j+1) N+edge j N*M j N:=by
  let z:=fun (a b:ℕ)=>H a*H b*P (j+1) ((a:ℚ)-b)
  change ((N:ℚ)+1)*(∑k∈antidiagonal (N+1),z k.1 k.2)=_
  rw [mul_sum]
  have s:(∑k∈antidiagonal (N+1),((N:ℚ)+1)*z k.1 k.2)=
      (∑k∈antidiagonal (N+1),(k.1:ℚ)*z k.1 k.2)+(∑k∈antidiagonal (N+1),(k.2:ℚ)*z k.1 k.2):=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro k hk
    have v:(k.1:ℚ)+k.2=(N:ℚ)+1:=by exact_mod_cast mem_antidiagonal.mp hk
    rw [←v,add_mul]
  rw [s,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ' (f:=fun k=>(k.2:ℚ)*z k.1 k.2)]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  unfold M;rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro k hk
  have a: (k.1:ℚ)+k.2=N:=by exact_mod_cast mem_antidiagonal.mp hk
  rw [←a];simp only [z,Nat.cast_add,Nat.cast_one]
  have u:=step j ((k.1:ℚ)+k.2) ((k.1:ℚ)-k.2)
  rw [show (k.1:ℚ)-k.2+1=k.1+1-k.2 by ring,show (k.1:ℚ)-k.2-1=k.1-(k.2+1) by ring] at u
  linear_combination H k.2*P (j+1) (k.1+1-k.2)*Hsucc k.1+
    H k.1*P (j+1) (k.1-(k.2+1))*Hsucc k.2+H k.1*H k.2*u
def ratio (j:ℕ):ℚ:=(2*(j:ℚ)+1)/(2*j+4)
def C : ℕ→ℚ→ℚ
  | 0,n=>(n+1)*(n+2)/8
  | j+1,n=>C j n*ratio j*(n-j)*(n+j+3)
theorem Cs (j:ℕ)(n:ℚ):C (j+1) n=C j n*ratio j*(n-j)*(n+j+3):=rfl
theorem adjacent (j:ℕ)(n:ℚ):
    C (j+1) (n+1)=C j n*ratio j*(n+j+3)*(n+j+4):=by
  induction j with
  | zero=>simp only [C,Nat.cast_zero];ring
  | succ j ih=>
    rw [Cs (j+1),ih,Cs j n];push_cast;ring
theorem abs0 (j:ℕ):C (j+1) 0=0:=by
  induction j with
  | zero=>simp [C]
  | succ j ih=>rw [Cs (j+1),ih];ring
theorem ctransport (j:ℕ)(n:ℚ):(n+1)*C (j+1) (n+1)=
    (n+2*j+5)*C (j+1) n+edge j n*C j n:=by
  rw [adjacent,Cs j n];unfold edge ratio
  field_simp [show 2*(j:ℚ)+4≠0 by positivity];ring
theorem closed (j N:ℕ):M j N=C j N:=by
  induction N generalizing j with
  | zero=>cases j with
    | zero=>rw [initial];rfl
    | succ j=>simp [M,p0,abs0]
  | succ N ih=>cases j with
    | zero=>rw [initial];rfl
    | succ j=>
      apply mul_left_cancel₀ (a:=((N:ℚ)+1)) (by positivity)
      rw [transport,ih,ih,Nat.cast_succ,ctransport]
#print axioms closed
end
end AdS4CFT3.MellinKKCentral
