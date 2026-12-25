import AdS4CFT3.MellinOddRROddSevenCollinearInverse
/-!
# Exact reciprocal-pole collinear projection at every physical odd shell

The true angular row at all higher odd shells is a finite
combination of reciprocals c+n multiplying the original
collinear hypergeometric row. The finite current inverse
annihilates the polynomial quotient and keeps the precise
remaining simple pole. This extends the first-odd
physical reciprocal projector to arbitrary A>1/2.
-/
namespace AdS4CFT3.MellinOddRRAllOddReciprocalProjector
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearInverse (dual)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRROddSevenCollinearInverse (reciprocal)
noncomputable section

def B (A:ℚ):ℚ:=2*A-1

def raw (A c:ℚ) (n:ℕ):ℚ:=poch A n^2/((n.factorial:ℚ)*poch (B A) n*(c+n))
def factor (A:ℚ) (J:ℕ):ℚ:=poch A J^2/((J.factorial:ℚ)*poch (B A) (2*J))

theorem term {A c:ℚ} (ha:1/2<A) (hc:0<c) (J n:ℕ) (N:n≤J):
    dual A n J*raw A c n=factor A J*
      ((-1:ℚ)^(J-n)*(J.choose n:ℚ)*poch (B A+n) J/(c+n)):=by
  have A0:0<A:=by linarith
  have B0:0<B A:=by unfold B;linarith
  have S:=append A n (J-n)
  rw [Nat.add_sub_of_le N] at S
  have T:=append (B A) (n+J) (J-n)
  rw [show n+J+(J-n)=2*J by omega,append (B A) n J] at T
  have C:((J.choose n:ℕ):ℚ)*(n.factorial:ℚ)*((J-n).factorial:ℚ)=J.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial N
  have C2:(J.choose n:ℚ)=J.factorial/((n.factorial:ℚ)*(J-n).factorial):=
    (eq_div_iff (by positivity)).mpr (by linear_combination C)
  unfold dual raw factor
  rw [if_pos N,show 2*A+(n:ℚ)+J-1=B A+((n+J:ℕ):ℚ) by unfold B;push_cast;ring,C2,S,T]
  field_simp (disch:=first | positivity | exact (positive (by positivity) _).ne') <;> ring

def quotient (A c:ℚ):ℕ→ℚ[X]
  | 0=>0
  | k+1=>C (poch (B A-c) k)+(X+C (B A+(k:ℚ)))*quotient A c k

theorem divide (A c v:ℚ) (J:ℕ):poch (B A+v) J=poch (B A-c) J+(v+c)*(quotient A c J).eval v:=by
  induction J with
  | zero=>simp [poch,quotient]
  | succ J ih=>rw [poch,poch,quotient,ih];simp only [eval_add,eval_mul,eval_X,eval_C];ring

theorem degree (A c:ℚ) (J:ℕ):(quotient A c (J+1)).natDegree≤J:=by
  induction J with
  | zero=>simp [quotient]
  | succ J ih=>
    rw [quotient]
    apply natDegree_add_le_of_degree_le
    · simp
    · have P:(X+C (B A+((J+1:ℕ):ℚ))).natDegree≤1:=by compute_degree
      exact natDegree_mul_le.trans (by omega)

theorem annihilation (A c:ℚ) (J:ℕ):
    ∑n∈range (J+1),(-1:ℚ)^(J-n)*(J.choose n:ℚ)*(quotient A c J).eval (n:ℚ)=0:=by
  cases J with
  | zero=>simp [quotient]
  | succ J=>
    have T:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      ((degree A c J).trans_lt (Nat.lt_succ_self J))) 0
    rw [fwdDiff_iter_eq_sum_shift] at T
    simpa only [Pi.zero_apply,zero_add,nsmul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast] using T

theorem inverse {A c:ℚ} (ha:1/2<A) (hc:0<c) (J:ℕ):
    project A (raw A c) J=
      (-1:ℚ)^J*poch A J^2/poch (B A) (2*J)*(poch (B A-c) J/poch c (J+1)):=by
  have B0:0<B A:=by unfold B;linarith
  have K (n:ℕ)(hn:n∈range (J+1)):dual A n J*raw A c n=factor A J*
      (((-1:ℚ)^(J-n)*(J.choose n:ℚ)*(quotient A c J).eval (n:ℚ))+
        poch (B A-c) J*((-1:ℚ)^(J-n)*(J.choose n:ℚ)/(c+n))):=by
    rw [term ha hc J n (by have:=mem_range.mp hn;omega),divide A c n J]
    field_simp (disch:=positivity) <;> ring
  unfold project
  rw [sum_congr rfl K,←mul_sum,sum_add_distrib,←mul_sum,annihilation,zero_add,reciprocal hc]
  unfold factor
  field_simp (disch:=first | positivity | exact (positive (by positivity) _).ne') <;> ring

#print axioms inverse
end
end AdS4CFT3.MellinOddRRAllOddReciprocalProjector
