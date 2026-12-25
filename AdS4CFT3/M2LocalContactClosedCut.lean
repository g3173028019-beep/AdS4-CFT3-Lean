import AdS4CFT3.M2LocalContactTraceHamiltonian
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
/-! # The exact matrix trace cut-and-join commutator
The equal-polarization trace opens at all m+1 possible sites.
After that opening, the opposite trace is *not* cyclically rotated:
it is cut at each of its n+1 positions with the exact ordering shown.
This distinction matters at finite rank in a noncommutative OPE. -/
noncomputable section
namespace AdS4CFT3.M2LocalHamiltonian
open Finset Matrix
open scoped IsMulCommutative
variable {I A:Type*}[Fintype I][DecidableEq I][Ring A][Algebra ℝ A]
abbrev Mat (I A:Type*):=Matrix I I A

def site (x:Mat I A):Subalgebra ℝ A:=Algebra.adjoin ℝ (Set.range fun e:I×I=>x e.1 e.2)
def lifted (x:Mat I A):Mat I (site x):=fun i j=>
  ⟨x i j,Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩

theorem site_commutes (x:Mat I A)(com:∀i j k l,Commute (x i j) (x k l)):
    IsMulCommutative (site x):=by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _;exact (com u.1 u.2 v.1 v.2).eq

theorem opened_trace (x:Mat I A)(b:A)(i j:I)(p q:ℝ)
    (com:∀r s t u,Commute (x r s) (x t u))
    (entry:∀u v,delta b (x u v)=
      (if j=u ∧ i=v then p else 0) • (1:A)-(if u=v then q else 0) • (1:A))(m:ℕ):
    delta b ((x^(m+1)).trace)=(m+1) • (p • ((x^m) i j)-q • (x^m).trace):=by
  letI:IsMulCommutative (site x):=site_commutes x com
  let φ:(site x)→+*A:=(site x).val.toRingHom
  have coeff (c:ℝ):φ (algebraMap ℝ (site x) c)=c • (1:A):=by rw [←Algebra.algebraMap_eq_smul_one];rfl
  have mp (t:ℕ):((lifted x)^t).map φ=x^t:=by rw [Matrix.map_pow];rfl
  have ep (t:ℕ)(a d:I):φ (((lifted x)^t) a d)=(x^t) a d:=congrFun (congrFun (mp t) a) d
  have tp (t:ℕ):φ (((lifted x)^t).trace)=(x^t).trace:=by rw [AddMonoidHom.map_trace,mp]
  let P:=algebraMap ℝ (site x) p
  let Q:=algebraMap ℝ (site x) q
  have link (u v:I):delta b (φ ((lifted x) u v))=φ ((Matrix.single j i P-Q • (1:Mat I (site x))) u v):=by
    change delta b (x u v)=_
    rw [entry,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,map_sub]
    change _=φ (if j=u ∧ i=v then P else 0)-φ (Q*(if u=v then 1 else 0))
    split_ifs <;>simp only [P,Q,coeff,map_zero,mul_one,mul_zero,zero_smul]
  have h:=projected_trace_generator φ b (lifted x) i j P Q link m
  simpa only [P,Q,ep,tp,coeff,smul_one_mul] using h

def hact (h:A)(x:Mat I A):Mat I A:=fun i j=>h*x i j-x i j*h

theorem hact_mul (h:A)(x y:Mat I A):hact h (x*y)=x*hact h y+hact h x*y:=by
  ext i j
  simp only [hact,Matrix.mul_apply,Matrix.add_apply,Finset.mul_sum,Finset.sum_mul,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib,mul_sub,sub_mul,mul_assoc]
  apply Finset.sum_congr rfl;intro k _;abel

theorem hact_power (h:A)(x:Mat I A)(m:ℕ):hact h (x^m)=dPower x (hact h x) m:=by
  induction m with
  | zero=>ext i j;by_cases e:i=j <;>simp [hact,dPower,Matrix.one_apply,e]
  | succ m ih=>rw [pow_succ,hact_mul,ih];rfl

theorem all_cuts (x v:Mat I A)(m:ℕ):
    dPower x v (m+1)=∑r∈range (m+1),x^r*v*x^(m-r):=by
  induction m with
  | zero=>simp [dPower]
  | succ m ih=>
    change x^(m+1)*v+dPower x v (m+1)*x=_
    rw [ih,Finset.sum_mul]
    conv_rhs=>rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,pow_zero,mul_one]
    rw [add_comm (x^(m+1)*v)]
    apply congrArg (·+x^(m+1)*v)
    apply Finset.sum_congr rfl;intro r hr
    have e:r≤m:=by simpa using hr
    rw [mul_assoc,←pow_succ,show m-r+1=m+1-r by omega]

theorem trace_action (h:A)(x:Mat I A):h*x.trace-x.trace*h=(hact h x).trace:=by
  simp only [hact,Matrix.trace,Matrix.diag,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem finite_trace_cuts (h:A)(y v:Mat I A)(acts:hact h y=v)(n:ℕ):
    h*(y^(n+1)).trace-(y^(n+1)).trace*h=
    ∑r∈range (n+1),(y^r*v*y^(n-r)).trace:=by
  rw [trace_action,hact_power,acts,all_cuts,Matrix.trace_sum]

#print axioms opened_trace
#print axioms finite_trace_cuts
end AdS4CFT3.M2LocalHamiltonian

