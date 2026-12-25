import AdS4CFT3.MellinOddKKClosedCollinearProjection
import AdS4CFT3.MellinOddKKBalancedBetaAdmissible
import AdS4CFT3.MellinOddKKCenteredBetaMoments
import Mathlib.Algebra.Group.ForwardDiff
/-!
# All-spin collinear inverse of the two independent loop-resolvent factors

At the first physical odd pole the actual summed angular
row is a common collinear kernel multiplied by
  4/(n+4)+3/(n+5).
Both rational poles are kept separate. Inverting the true
finite collinear kernel kills each polynomial quotient
via its Newton difference, leaving the two reciprocal
factors. Their exact combination gives the all-spin shape.
No tree OPE coefficient is used.
-/
namespace AdS4CFT3.MellinOddRROddSevenCollinearInverse
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearInverse (dual)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCenteredBetaMoments (one_poch)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def raw (c:ℚ) (n:ℕ):ℚ:=poch (7/2) n^2/((n.factorial:ℚ)*poch 6 n*(c+n))
def factor (J:ℕ):ℚ:=poch (7/2) J^2/((J.factorial:ℚ)*poch 6 (2*J))

theorem term {c:ℚ} (hc:0<c) (J n:ℕ) (N:n≤J):
    dual (7/2) n J*raw c n=factor J*
      ((-1:ℚ)^(J-n)*(J.choose n:ℚ)*poch (6+n) J/(c+n)):=by
  have S:=append (7/2:ℚ) n (J-n)
  rw [Nat.add_sub_of_le N] at S
  have T:=append (6:ℚ) (n+J) (J-n)
  rw [show n+J+(J-n)=2*J by omega,append (6:ℚ) n J] at T
  have C:((J.choose n:ℕ):ℚ)*(n.factorial:ℚ)*((J-n).factorial:ℚ)=J.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial N
  have C2:(J.choose n:ℚ)=J.factorial/((n.factorial:ℚ)*(J-n).factorial):=
    (eq_div_iff (by positivity)).mpr (by linear_combination C)
  unfold dual raw factor
  rw [if_pos N,show (2*(7/2:ℚ)+(n:ℚ)+J-1)=6+((n+J:ℕ):ℚ) by push_cast;ring,
    C2,S,T]
  field_simp (disch:=first | positivity | exact (positive (by positivity) _).ne') <;> ring

def quotient (c:ℚ):ℕ→ℚ[X]
  | 0=>0
  | k+1=>C (poch (6-c) k)+(X+C (6+(k:ℚ)))*quotient c k

theorem divide (c v:ℚ) (J:ℕ):poch (6+v) J=poch (6-c) J+(v+c)*(quotient c J).eval v:=by
  induction J with
  | zero=>simp [poch,quotient]
  | succ J ih=>rw [poch,poch,quotient,ih];simp only [eval_add,eval_mul,eval_X,eval_C];ring

theorem degree (c:ℚ) (J:ℕ):(quotient c (J+1)).natDegree≤J:=by
  induction J with
  | zero=>simp [quotient]
  | succ J ih=>
    rw [quotient]
    apply natDegree_add_le_of_degree_le
    · simp
    · have P:(X+C (6+((J+1:ℕ):ℚ))).natDegree≤1:=by compute_degree
      exact natDegree_mul_le.trans (by omega)

theorem annihilation (c:ℚ) (J:ℕ):
    ∑n∈range (J+1),(-1:ℚ)^(J-n)*(J.choose n:ℚ)*(quotient c J).eval (n:ℚ)=0:=by
  cases J with
  | zero=>simp [quotient]
  | succ J=>
    have T:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      ((degree c J).trans_lt (Nat.lt_succ_self J))) 0
    rw [fwdDiff_iter_eq_sum_shift] at T
    push_cast at T
    simpa only [Pi.zero_apply,zero_add,nsmul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast] using T

theorem sign (J n:ℕ)(N:n≤J):(-1:ℚ)^(J-n)=(-1:ℚ)^J*(-1:ℚ)^n:=by
  conv_rhs=>rw [show J=(J-n)+n by omega,pow_add]
  have T:(-1:ℚ)^n*(-1:ℚ)^n=1:=by rw [←mul_pow];norm_num
  rw [mul_assoc,T,mul_one]

theorem beta_row {c:ℚ} (hc:0<c) (n:ℕ):B c 1 n 0=c/(c+n):=by
  unfold B
  simp only [Nat.add_zero,poch, mul_one]
  have A:=append c 1 n
  rw [show 1+n=n+1 by omega,poch,show poch c 1=c by simp [poch]] at A
  have P:poch c n≠0:=(positive hc _).ne'
  have Q:poch (c+1) n≠0:=(positive (by positivity) _).ne'
  field_simp [P,Q]
  norm_num only [Nat.cast_one] at A
  linear_combination A

theorem reciprocal {c:ℚ} (hc:0<c) (J:ℕ):
    (∑n∈range (J+1),(-1:ℚ)^(J-n)*(J.choose n:ℚ)/(c+n))=
      (-1:ℚ)^J*(J.factorial:ℚ)/poch c (J+1):=by
  have H:=MellinOddKKBalancedBetaAdmissible.alternating (u:=c) (v:=1) J
    (positive (by positivity) _).ne'
  have T:∑n∈range (J+1),(-1:ℚ)^(J-n)*(J.choose n:ℚ)/(c+n)=
      (-1:ℚ)^J/c*(∑n∈range (J+1),(-1:ℚ)^n*(J.choose n:ℚ)*B c 1 n 0):=by
    rw [mul_sum];apply sum_congr rfl;intro n hn
    rw [sign J n (by have:=mem_range.mp hn;omega),beta_row hc]
    field_simp [hc.ne',show c+(n:ℚ)≠0 by positivity] <;> ring
  rw [T,H]
  unfold B
  simp only [poch,one_poch,zero_add,one_mul]
  have A:=append c 1 J
  rw [show 1+J=J+1 by omega,show poch c 1=c by simp [poch]] at A
  rw [←show poch c (J+1)=(c+↑J)*poch c J from rfl,A]
  norm_num only [Nat.cast_one]
  field_simp [hc.ne',(positive (by positivity:0<c+1) _).ne'] <;> ring

theorem inverse {c:ℚ} (hc:0<c) (J:ℕ):
    project (7/2) (raw c) J=
      (-1:ℚ)^J*poch (7/2) J^2/poch 6 (2*J)*(poch (6-c) J/poch c (J+1)):=by
  have K (n:ℕ)(hn:n∈range (J+1)):dual (7/2) n J*raw c n=factor J*
      (((-1:ℚ)^(J-n)*(J.choose n:ℚ)*(quotient c J).eval (n:ℚ))+
        poch (6-c) J*((-1:ℚ)^(J-n)*(J.choose n:ℚ)/(c+n))):=by
    rw [term hc J n (by have:=mem_range.mp hn;omega),divide c n J]
    field_simp (disch:=positivity) <;> ring
  unfold project
  rw [sum_congr rfl K,←mul_sum,sum_add_distrib,←mul_sum,annihilation,zero_add,reciprocal hc]
  unfold factor
  field_simp (disch:=first | positivity | exact (positive (by positivity) _).ne') <;> ring

def combined (n:ℕ):ℚ:=4*raw 4 n+3*raw 5 n

theorem factorial_rise (a J:ℕ):poch ((a:ℚ)+1) J=((a+J).factorial:ℚ)/(a.factorial:ℚ):=by
  apply (eq_div_iff (by positivity)).2
  rw [←one_poch a,mul_comm,←show (1:ℚ)+a=(a:ℚ)+1 by ring,←append,one_poch]

theorem rational_pair (J:ℕ):
    4*poch 2 J/poch 4 (J+1)+3*poch 1 J/poch 5 (J+1)=
      24/(((J:ℚ)+1)*(J+3)*(J+5)):=by
  rw [show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,factorial_rise 1,
    show (4:ℚ)=((3:ℕ):ℚ)+1 by norm_num,factorial_rise 3,one_poch,
    show (5:ℚ)=((4:ℕ):ℚ)+1 by norm_num,factorial_rise 4]
  norm_num [Nat.factorial]
  rw [show 4+J=(J+3)+1 by omega,Nat.factorial_succ,
    show 3+J=(J+2)+1 by omega,Nat.factorial_succ,
    show J+2=(J+1)+1 by omega,Nat.factorial_succ,
    show 1+J=J+1 by omega,Nat.factorial_succ]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem projected (J:ℕ):project (7/2) combined J=
    (-1:ℚ)^J*poch (7/2) J^2/poch 6 (2*J)*
      (24/(((J:ℚ)+1)*(J+3)*(J+5))) :=by
  have E:project (7/2) combined J=4*project (7/2) (raw 4) J+3*project (7/2) (raw 5) J:=by
    unfold project combined
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro;intro;ring
  rw [E,inverse (by norm_num:0<(4:ℚ)),inverse (by norm_num:0<(5:ℚ))]
  norm_num only [show (6:ℚ)-4=2 by norm_num,show (6:ℚ)-5=1 by norm_num]
  rw [←rational_pair J];ring

#print axioms projected
end
end AdS4CFT3.MellinOddRROddSevenCollinearInverse
