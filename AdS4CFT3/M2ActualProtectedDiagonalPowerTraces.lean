import AdS4CFT3.M2ActualProtectedDiagonalBlockProduct
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Every actual positive power sum is a true protected single-cycle trace

For a cyclic trace on the actual diagonal matrix, a nonzero
color assignment must be constant along the original cycle.
Successive slots give all slots, so the surviving assignments
are exactly the independent single colors, even at finite rank
and at degenerate eigenvalues. The original degree-zero trace
also realizes the unit. This gives actual algebra generators
inside the exact degree-restricted protected diagonal images.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedDiagonalPowerTraces
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType Coloring TraceCoefficients blockProduct)
open M2ActualProtectedTracePolynomialEvaluation (contract actual_trace_eval)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagTrace diagMap diagonalRestrict eval_diagonalRestrict diagMap_apply)
open M2ActualProtectedDiagonalBlockProduct (actual_diag_product)
variable {N:ℕ}

theorem cycle_constant (d:ℕ) (u:Coloring N (d+1))
    (H:∀i, u i=u (finRotate (d+1) i)):
    ∀i,u i=u 0:=by
  intro i
  induction i using Fin.induction with
  | zero=>rfl
  | succ i IH=>
    have E:finRotate (d+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
    rw [←E,←H i.castSucc,IH]

def constantColors (N d:ℕ):Fin N≃{u:Coloring N (d+1)//∀i,u i=u 0} where
  toFun c:=⟨fun _=>c,fun _=>rfl⟩
  invFun u:=u.val 0
  left_inv c:=rfl
  right_inv u:=Subtype.ext (funext (fun i=>(u.property i).symm))

theorem cycle_contract (d:ℕ) (v:Fin N→ℂ):
    contract (finRotate (d+1)) (Matrix.diagonal v)=∑c:Fin N,(v c)^(d+1):=by
  classical
  let good (u:Coloring N (d+1)):Prop:=∀i,u i=u 0
  unfold contract
  rw [←Fintype.sum_subtype_add_sum_subtype good
    (fun u=>∏i:Fin (d+1),Matrix.diagonal v (u i) (u (finRotate (d+1) i)))]
  have bad_zero:(∑u:{u:Coloring N (d+1)//¬good u},
      ∏i:Fin (d+1),Matrix.diagonal v (u.val i) (u.val (finRotate (d+1) i)))=0:=by
    apply sum_eq_zero
    intro u _
    have Z:∃i:Fin (d+1),u.val i≠u.val (finRotate (d+1) i):=by
      by_contra! H
      exact u.property (cycle_constant d u.val H)
    obtain ⟨i,I⟩:=Z
    apply Finset.prod_eq_zero (mem_univ i)
    simp only [Matrix.diagonal_apply,if_neg I]
  rw [bad_zero,add_zero,←Equiv.sum_comp (constantColors N d)]
  apply sum_congr rfl
  intro c _
  simp [constantColors,Matrix.diagonal_apply]

theorem actual_single_cycle_powerSum (d:ℕ):
    diagTrace (N:=N) (finRotate (d+1))=psum (Fin N) ℂ (d+1):=by
  apply MvPolynomial.funext
  intro v
  rw [diagTrace,eval_diagonalRestrict,actual_trace_eval,cycle_contract]
  simp [psum]

theorem actual_zero_trace_unit:
    diagTrace (N:=N) (1:TraceType 0)=1:=by
  apply MvPolynomial.funext
  intro v
  rw [diagTrace,eval_diagonalRestrict,actual_trace_eval]
  simp [contract]

theorem trace_in_range (s:TraceType n):
    diagTrace (N:=N) s∈LinearMap.range (diagMap N n):=by
  classical
  refine ⟨Pi.single s 1,?_⟩
  rw [diagMap_apply,Finset.sum_eq_single s]
  · simp
  · intro t _ H
    simp [Pi.single_eq_of_ne H]
  · simp

theorem positive_power_sum_in_range (n:ℕ) (H:0<n):
    psum (Fin N) ℂ n∈LinearMap.range (diagMap N n):=by
  obtain ⟨d,rfl⟩:∃d:ℕ,n=d+1:=⟨n-1,by omega⟩
  rw [←actual_single_cycle_powerSum]
  exact trace_in_range _

theorem unit_in_range: (1:DiagPoly N)∈LinearMap.range (diagMap N 0):=by
  rw [←actual_zero_trace_unit]
  exact trace_in_range _

theorem actual_range_mul {m n:ℕ} {f g:DiagPoly N}
    (F:f∈LinearMap.range (diagMap N m)) (G:g∈LinearMap.range (diagMap N n)):
    f*g∈LinearMap.range (diagMap N (m+n)):=by
  obtain ⟨a,rfl⟩:=F
  obtain ⟨b,rfl⟩:=G
  exact ⟨blockProduct a b,actual_diag_product a b⟩

end M2ActualProtectedDiagonalPowerTraces
#print axioms AdS4CFT3.M2ActualProtectedDiagonalPowerTraces.positive_power_sum_in_range
