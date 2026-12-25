import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Signed Cartan Wilson winding and the Newton charge grading

Ordinary Newton generation is not sufficient for the physical grading:
an interpolating polynomial at fixed flavor need not have neutral
central charge. For each exterior degree p the universal Newton
polynomial can be chosen homogeneous for the *integer winding charge*,
using inputs of uniform orientation. In particular the top exterior
polynomial has charge +N on one orientation and -N on the other.
No division by an eigenvalue difference or by an index occurs. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N:ℕ}{σ:Type*}

def cartanExteriorValue(x:Fin N→ℂ)(p:ℕ):ℂ:=
  MvPolynomial.eval x (MvPolynomial.esymm (Fin N) ℂ p)

def cartanPositivePowerTrace(x:Fin N→ℂ)(j:ℕ):ℂ:=∑i:Fin N,x i^j

theorem cartanExterior_zero(x:Fin N→ℂ):cartanExteriorValue x 0=1:=by
  simp [cartanExteriorValue,esymm_zero]

theorem cartanExterior_top(x:Fin N→ℂ):cartanExteriorValue x N=∏i:Fin N,x i:=by
  unfold cartanExteriorValue
  rw [esymm]
  have E:(univ:Finset (Fin N)).powersetCard N={univ}:=by
    simpa only [card_univ,Fintype.card_fin] using powersetCard_self (univ:Finset (Fin N))
  rw [E,sum_singleton]
  simp

theorem cartanExterior_newton(x:Fin N→ℂ)(p:ℕ):
    (p:ℂ)*cartanExteriorValue x p=(-1:ℂ)^(p+1)*
      ∑b∈(antidiagonal p).filter (fun b:ℕ×ℕ=>b.1<p),
        (-1:ℂ)^b.1*cartanExteriorValue x b.1*cartanPositivePowerTrace x b.2:=by
  have E:=congrArg (MvPolynomial.eval x) (mul_esymm_eq_sum (Fin N) ℂ p)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,MvPolynomial.psum,
    MvPolynomial.eval_X,cartanExteriorValue,cartanPositivePowerTrace] using E

/-- Charge-homogeneous Newton polynomial using a chosen orientation
of all the first N winding traces. This is universal on root lists
and does not use interpolation at a given Bethe parameter. -/
theorem signed_winding_newton_grade (w:σ→ℤ)(label:Fin N→σ)(s:ℤ)
    (W:∀i,w (label i)=s*((i.val:ℤ)+1))(p:ℕ)(pN:p≤N):
    ∃P:MvPolynomial σ ℂ,P.IsWeightedHomogeneous w (s*(p:ℤ)) ∧
      ∀(x:Fin N→ℂ)(v:σ→ℂ),
        (∀i,v (label i)=cartanPositivePowerTrace x (i.val+1))→
        MvPolynomial.eval v P=cartanExteriorValue x p:=by
  induction p using Nat.strong_induction_on with
  | ind p ih=>
    by_cases P0:p=0
    · subst p
      refine ⟨1,by simpa using isWeightedHomogeneous_one ℂ w,?_⟩
      intro x v _
      rw [map_one,cartanExterior_zero]
    let prev(i:ℕ):MvPolynomial σ ℂ:=if L:i<p then (ih i L (by omega)).choose else 0
    have ph(i:ℕ)(L:i<p):(prev i).IsWeightedHomogeneous w (s*(i:ℤ)):=by
      dsimp only [prev]
      rw [dif_pos L]
      exact (ih i L (by omega)).choose_spec.1
    have pe(i:ℕ)(L:i<p)(x:Fin N→ℂ)(v:σ→ℂ)
        (V:∀i,v (label i)=cartanPositivePowerTrace x (i.val+1)):
        MvPolynomial.eval v (prev i)=cartanExteriorValue x i:=by
      dsimp only [prev]
      rw [dif_pos L]
      exact (ih i L (by omega)).choose_spec.2 x v V
    let t:Finset (ℕ×ℕ):=(antidiagonal p).filter (fun b=>b.1<p)
    have valid(b:ℕ×ℕ)(bt:b∈t):0<b.2∧b.2≤N:=by
      obtain ⟨A,L⟩:=mem_filter.mp bt
      have E:=mem_antidiagonal.mp A
      omega
    let q(j:ℕ):MvPolynomial σ ℂ:=
      if L:0<j∧j≤N then X (label ⟨j-1,by omega⟩) else 0
    have qh(j:ℕ)(L:0<j∧j≤N):
        (q j).IsWeightedHomogeneous w (s*(j:ℤ)):=by
      dsimp only [q]
      rw [dif_pos L]
      have G:=isWeightedHomogeneous_X ℂ w (label ⟨j-1,by omega⟩)
      rw [W] at G
      convert G using 2
      push_cast
      omega
    have qe(j:ℕ)(L:0<j∧j≤N)(x:Fin N→ℂ)(v:σ→ℂ)
        (V:∀i,v (label i)=cartanPositivePowerTrace x (i.val+1)):
        MvPolynomial.eval v (q j)=cartanPositivePowerTrace x j:=by
      dsimp only [q]
      rw [dif_pos L,eval_X,V]
      congr 1
      change j-1+1=j
      omega
    let Q:=∑b∈t,C ((-1:ℂ)^b.1)*prev b.1*q b.2
    refine ⟨C ((p:ℂ)⁻¹*(-1)^(p+1))*Q,?_,?_⟩
    · apply MvPolynomial.IsWeightedHomogeneous.C_mul
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro b bt
      obtain ⟨A,L⟩:=mem_filter.mp bt
      have E:=mem_antidiagonal.mp A
      have G:=((ph b.1 L).C_mul ((-1:ℂ)^b.1)).mul (qh b.2 (valid b bt))
      convert G using 1
      rw [←mul_add,←Nat.cast_add,E]
    · intro x v V
      have Qe:MvPolynomial.eval v Q=
          ∑b∈t,(-1:ℂ)^b.1*cartanExteriorValue x b.1*cartanPositivePowerTrace x b.2:=by
        dsimp only [Q]
        rw [map_sum]
        apply sum_congr rfl
        intro b bt
        obtain ⟨_,L⟩:=mem_filter.mp bt
        rw [map_mul,map_mul,eval_C,pe _ L x v V,qe _ (valid b bt) x v V]
      rw [map_mul,eval_C,Qe,mul_assoc,←cartanExterior_newton]
      rw [←mul_assoc,inv_mul_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast P0),one_mul]

#print axioms cartanExterior_newton
#print axioms signed_winding_newton_grade
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
