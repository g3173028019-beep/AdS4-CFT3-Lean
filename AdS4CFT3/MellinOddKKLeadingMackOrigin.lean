import AdS4CFT3.MellinOddKKIntegerAngular
/-!
# The first actual Newton node at arbitrary spin before collinear amputation

At zero radial and angular shift the b,c legs of the four-index
Mack contraction vanish unless b=c=0. The remaining w ladders
pair with the opposite v ladders; their signs cancel exactly.
A finite Vandermonde convolution evaluates the surviving two-leg
sum for every spin J. This is an endpoint normalization, not an
assumption of all-spin Hahn orthogonality at the other Newton nodes.
-/
namespace AdS4CFT3.MellinOddKKLeadingMackOrigin
open Finset
open MellinOddKKIntegerAngular (ladder isum core term shell multinomial)
noncomputable section

theorem front (z:ℤ) (n:ℕ):ladder z (n+1)=z*ladder (z+2) n:=by
  induction n with
  | zero=>simp [ladder]
  | succ n ih=>
    calc _=(z+2*(n+1:ℕ))*ladder z (n+1):=rfl
         _=_:=by rw [ih,ladder];push_cast;ring

/-- A reversed w ladder cancels against its opposite v ladder
without ever dividing by a possibly vanishing factor. -/
theorem reverse_pair (z:ℤ) (a r:ℕ):
    ladder (2-z-2*((a+r:ℕ):ℤ)) r*ladder z a=(-1:ℤ)^r*ladder z (a+r):=by
  induction r with
  | zero=>simp [ladder]
  | succ r ih=>
    rw [front,show 2-z-2*((a+(r+1):ℕ):ℤ)+2=2-z-2*((a+r:ℕ):ℤ) by push_cast;ring,
      mul_assoc,ih,show a+(r+1)=a+r+1 by omega,ladder,pow_succ]
    push_cast;ring

theorem pascal (n:ℕ) (f:ℕ→ℤ):
    (∑a∈range (n+2),((n+1).choose a:ℤ)*f a)=
      (∑a∈range (n+1),(n.choose a:ℤ)*f a)+(∑a∈range (n+1),(n.choose a:ℤ)*f (a+1)):=by
  have run:(∑a∈range (n+1),(n.choose (a+1):ℤ)*f (a+1))+f 0=
      ∑a∈range (n+1),(n.choose a:ℤ)*f a:=by
    calc _=∑a∈range (n+2),(n.choose a:ℤ)*f a:=by
           rw [sum_range_succ' (fun a=>(n.choose a:ℤ)*f a)];simp
         _=_:=by rw [sum_range_succ];simp
  rw [sum_range_succ' (fun a=>((n+1).choose a:ℤ)*f a)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul]
  linear_combination run

theorem convolution (x y:ℤ) (n:ℕ):
    (∑a∈range (n+1),(n.choose a:ℤ)*ladder x a*ladder y (n-a))=ladder (x+y) n:=by
  induction n with
  | zero=>simp [ladder]
  | succ n ih=>
    change (∑a∈range (n+2),((n+1).choose a:ℤ)*ladder x a*ladder y (n+1-a))=
      (x+y+2*(n:ℤ))*ladder (x+y) n
    simp_rw [mul_assoc]
    rw [pascal n (fun a=>ladder x a*ladder y (n+1-a)),←sum_add_distrib,←ih,mul_sum]
    apply sum_congr rfl;intro a ha
    have A:a≤n:=by have :=mem_range.mp ha;omega
    rw [show n+1-a=(n-a)+1 by omega,show n+1-(a+1)=n-a by omega,ladder,ladder,
      Nat.cast_sub A];ring

theorem axis (V:ℤ) (J a:ℕ) (ha:a≤J):
    term V J 0 0 0 a 0 0 (J-a)=
      (J.choose a:ℤ)*ladder (V-1) a*ladder (V-1) (J-a)*ladder V J^2:=by
  let w:=2-V-2*(J:ℤ)
  have X:ladder w (J-a)*ladder V a=(-1:ℤ)^(J-a)*ladder V J:=by
    simpa only [w,show a+(J-a)=J by omega] using reverse_pair V a (J-a)
  have Y:ladder w a*ladder V (J-a)=(-1:ℤ)^a*ladder V J:=by
    simpa only [w,show J-a+a=J by omega] using reverse_pair V (J-a) a
  have sign:((-1:ℤ)^J)^2=1:=by rw [←pow_mul,mul_comm, pow_mul];norm_num
  have combine:((-1:ℤ)^J)*((ladder w (J-a)*ladder V a)*(ladder w a*ladder V (J-a)))=ladder V J^2:=by
    rw [X,Y]
    calc _=((-1:ℤ)^J)*(((-1:ℤ)^(J-a))*(-1)^a)*ladder V J^2:=by ring
         _=_:=by rw [←pow_add,show J-a+a=J by omega,←sq,sign,one_mul]
  unfold term core multinomial
  simp only [Nat.zero_mul,Nat.mul_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.mul_one,Nat.zero_add,
    Nat.add_zero,Nat.cast_zero,mul_zero,add_zero,neg_zero,ladder,one_mul,mul_one,
    show J-(J-a)=a by omega,show a+(J-a)=J by omega]
  change _=(J.choose a:ℤ)*ladder (V-1) a*ladder (V-1) (J-a)*ladder V J^2
  rw [←combine];dsimp only [w];ring

theorem integer_sum (f:ℕ→ℤ) (n:ℕ):isum f n=∑a∈range n,f a:=by
  induction n with
  | zero=>simp [isum]
  | succ n ih=>rw [isum,ih,sum_range_succ]

theorem origin (V:ℤ) (J:ℕ):
    shell V J 0 0 0=ladder (2*V-2) J*ladder V J^2:=by
  have O (f:ℕ→ℤ):isum f 1=f 0:=by simp [isum]
  unfold shell
  simp only [Nat.zero_min,Nat.mul_zero,Nat.sub_zero,Nat.zero_add,O]
  rw [integer_sum,show 2*V-2=(V-1)+(V-1) by ring,←convolution,Finset.sum_mul]
  apply sum_congr rfl
  intro a ha
  exact axis V J a (by have :=mem_range.mp ha;omega)

#print axioms reverse_pair
#print axioms origin
end
end AdS4CFT3.MellinOddKKLeadingMackOrigin
