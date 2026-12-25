import AdS4CFT3.MellinOddKKClosedSourceProjection
import AdS4CFT3.MellinOddKKProjectedRadialRecursion
/-!
# General physical odd-charge primary recursion with closed incoming source

Every full source term is now evaluated by one rising ratio. Every
radial ancestor is an actual integrated Mack descendant, whose
standard even-collinear band was proved earlier. The complete
original Ward problem has therefore become a decreasing radial
recursion with q+1 bare source terms and q(q+3)/2 radial ancestor
transfers. Both counts are independent of the target spin l.
-/
namespace AdS4CFT3.MellinOddKKClosedProjectedRecurrence
open Finset
open MellinOddKKChargeReadout (a₀ B₀ residue₀ spectrum head₀)
open MellinOddKKClosedSourceProjection (answer even_source)
open MellinOddKKProjectedRadialRecursion (entry angular)
noncomputable section

def exactSource (p:ℚ) (q l:ℕ):ℚ:=
    ∑k∈range (q+1),residue₀ p q k*answer (a₀ p+q) (B₀ p+2*q-k) (2*l)

theorem angular_exact (p q l:ℕ) (hp:1<(p:ℚ)):
    angular p q l=exactSource p q l:=even_source hp q l

theorem physical (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=(exactSource p q l-
      ∑i∈range q,∑k∈range (q-i+1),entry p q l i (l+k))/head₀ p q (2*l):=by
  rw [←angular_exact p q l hp]
  exact MellinOddKKProjectedRadialRecursion.physical p q l hp

theorem primary (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 0 l=exactSource p 0 l/head₀ p 0 (2*l):=by
  rw [physical p 0 l hp];simp

theorem first_inward (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 1 l=(exactSource p 1 l-entry p 1 l 0 l-entry p 1 l 0 (l+1))/head₀ p 1 (2*l):=by
  rw [physical p 1 l hp]
  simp only [range_one,sum_singleton,Nat.sub_zero,show 1+1=2 by decide,sum_range_succ,Nat.add_zero]
  ring

theorem count (q:ℕ):2*(∑i∈range q,(q-i+1))=q*(q+3):=by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [sum_range_succ]
    have E:(∑i∈range q,(q+1-i+1))=(∑i∈range q,(q-i+1))+q:=by
      calc
        _=∑i∈range q,((q-i+1)+1):=by
          apply sum_congr rfl;intro i hi
          have I:=mem_range.mp hi;omega
        _=_:=by rw [sum_add_distrib];simp
    rw [E,show q+1-q+1=2 by omega]
    rw [Nat.mul_add,Nat.mul_add,ih]
    ring

#print axioms physical
end
end AdS4CFT3.MellinOddKKClosedProjectedRecurrence
