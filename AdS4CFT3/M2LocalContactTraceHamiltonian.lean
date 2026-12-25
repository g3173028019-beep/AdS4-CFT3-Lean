import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! # Trace Hamiltonians for equal-polarization protected matrices
A derivative of a trace may be cyclically rotated *inside its
commuting polarization algebra*. We do not cyclically rotate traces
in the noncommutative operator algebra. A ring homomorphism into that
larger algebra transports the infinitesimal trace formula to actual
commutators with an arbitrary opposite-polarization entry. -/
noncomputable section
namespace AdS4CFT3.M2LocalHamiltonian
open Finset Matrix
variable {R A I:Type*}[CommRing R][Ring A][Fintype I][DecidableEq I]

def delta (b t:A):A:=t*b-b*t
theorem delta_one (b:A):delta b 1=0:=by simp [delta]
theorem delta_zero (b:A):delta b 0=0:=by simp [delta]
theorem delta_mul (b s t:A):delta b (s*t)=s*delta b t+delta b s*t:=by
  simp only [delta,mul_sub,sub_mul,mul_assoc];abel
theorem delta_sum {J:Type*}(b:A)(s:Finset J)(u:J→A):
    delta b (∑j∈s,u j)=∑j∈s,delta b (u j):=by simp [delta,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

def dPower {S:Type*}[Ring S](x v:Matrix I I S):ℕ→Matrix I I S
  | 0=>0
  | n+1=>x^n*v+dPower x v n*x

theorem power_contact (φ:R→+*A)(b:A)(x v:Matrix I I R)
    (base:∀i j,delta b (φ (x i j))=φ (v i j))(m:ℕ)(i j:I):
    delta b (φ ((x^m) i j))=φ (dPower x v m i j):=by
  induction m generalizing i j with
  | zero=>by_cases e:i=j <;>simp [dPower,Matrix.one_apply,e,delta]
  | succ m ih=>
    rw [pow_succ,Matrix.mul_apply,map_sum,delta_sum,dPower,Matrix.add_apply]
    simp only [Matrix.mul_apply,map_add,map_sum,map_mul,delta_mul,ih,base,Finset.sum_add_distrib]

/-- After taking the trace the m+1 different ways of opening the
equal-polarization trace agree. Keeping an arbitrary additional power
on the right makes the induction valid without entrywise commutations
in the eventual noncommutative target algebra. -/
theorem traced_dPower (x v:Matrix I I R)(m r:ℕ):
    (dPower x v (m+1)*x^r).trace=(m+1) • (v*x^(m+r)).trace:=by
  induction m generalizing r with
  | zero=>simp [dPower]
  | succ m ih=>
    change ((x^(m+1)*v+dPower x v (m+1)*x)*x^r).trace=_
    rw [add_mul,Matrix.trace_add,mul_assoc,mul_assoc,←pow_succ',ih]
    have rotate:(x^(m+1)*(v*x^r)).trace=(v*x^(m+(r+1))).trace:=by
      rw [Matrix.trace_mul_comm,mul_assoc,←pow_add]
      rw [show r+(m+1)=m+(r+1) by omega]
    rw [rotate]
    rw [show m+1+r=m+(r+1) by omega]
    simp only [nsmul_eq_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_one];ring

theorem trace_hamiltonian (φ:R→+*A)(b:A)(x v:Matrix I I R)
    (base:∀i j,delta b (φ (x i j))=φ (v i j))(m:ℕ):
    delta b (φ ((x^(m+1)).trace))=(m+1) • φ ((v*x^m).trace):=by
  have entries:delta b (φ ((x^(m+1)).trace))=φ ((dPower x v (m+1)).trace):=by
    simp only [Matrix.trace,Matrix.diag,map_sum,delta_sum,power_contact φ b x v base]
  have tr:(dPower x v (m+1)).trace=(m+1) • (v*x^m).trace:=by simpa using traced_dPower x v m 0
  rw [entries,tr,map_nsmul]

/-- Projected traceless or full matrix direction: closing the index
loop evaluates a genuine matrix entry minus the diagonal trace piece.
The two coefficients need not be nonzero. -/
theorem single_trace_direction (x:Matrix I I R)(i j:I)(p q:R):
    ((Matrix.single j i p-q • (1:Matrix I I R))*x).trace=p*x i j-q*x.trace:=by
  rw [sub_mul,Matrix.trace_sub,Matrix.trace_single_mul,smul_one_mul,Matrix.trace_smul];rfl

theorem projected_trace_generator (φ:R→+*A)(b:A)(x:Matrix I I R)(i j:I)(p q:R)
    (entry:∀a d,delta b (φ (x a d))=φ ((Matrix.single j i p-q • (1:Matrix I I R)) a d))(m:ℕ):
    delta b (φ ((x^(m+1)).trace))=(m+1) • (φ p*φ ((x^m) i j)-φ q*φ ((x^m).trace)):=by
  rw [trace_hamiltonian φ b x _ entry,single_trace_direction,map_sub,map_mul,map_mul]

#print axioms power_contact
#print axioms projected_trace_generator
end AdS4CFT3.M2LocalHamiltonian

