import AdS4CFT3.TwistedABJMActualTripledComplementaryTwistedEnergy
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Matrix of the exact two-pair phase-twisted signed work

Write the actual entries required by the paired Fourier
similarity, and verify their matrix action is the already
proved strict signed-work action. Unit phase and strictly
negative imaginary pair slopes give a nonsingular matrix
at every positive Chern--Simons level, without appealing
to a determinant conjecture.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Matrix Complex Finset
open TwistedEnergy
variable {N:ℕ}

def twistedMatrix(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ):Matrix (Fin N⊕Fin N) (Fin N⊕Fin N) ℂ:=
  Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if a=b then (k:ℂ)-∑v:Fin N,∑c:Fin 2,g c a v else 0
  | .inl a,.inr b=>∑c:Fin 2,p c*g c a b
  | .inr a,.inl b=> -(∑c:Fin 2,conj (p c)*g c b a)
  | .inr a,.inr b=>if a=b then (k:ℂ)+∑v:Fin N,∑c:Fin 2,g c v a else 0

theorem twisted_lower_action(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N)(i:Fin N):
    (twistedMatrix k g p).mulVec w (.inl i)=action k g p w (.inl i):=by
  simp [twistedMatrix,action,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_sub,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_mul,←Finset.sum_mul,mul_comm,mul_left_comm]
  ring
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem twisted_upper_action(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N)(i:Fin N):
    (twistedMatrix k g p).mulVec w (.inr i)=action k g p w (.inr i):=by
  simp [twistedMatrix,action,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_sub,add_mul,
    Finset.sum_sub_distrib,Finset.sum_mul,←Finset.sum_mul,mul_comm,mul_left_comm,Finset.sum_neg_distrib]
  ring
  have A:(∑x:Fin N,(w (Sum.inr i)*g 0 x i+w (Sum.inr i)*g 1 x i))=
      w (Sum.inr i)*(∑x:Fin N,(g 0 x i+g 1 x i)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have B:(∑x:Fin N,(-(w (Sum.inl x)*g 1 x i*conj (p 1))-w (Sum.inl x)*g 0 x i*conj (p 0)))=
      -(∑x:Fin N,(conj (p 1)*w (Sum.inl x)*g 1 x i+conj (p 0)*g 0 x i*w (Sum.inl x))) :=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [A,B]
  ring

theorem actual_twisted_matrix_action(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N):
    (twistedMatrix k g p).mulVec w=action k g p w:=by
  funext i
  cases i with
  | inl i=>exact twisted_lower_action k g p w i
  | inr i=>exact twisted_upper_action k g p w i

theorem actual_twisted_matrix_det_nonzero {k:ℕ}(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)
    (P:∀a,‖p a‖=1)(D:∀i j a,0< -(g a i j).im):
    (twistedMatrix k g p).det≠0:=by
  intro E
  obtain ⟨w,NZ,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
  rw [actual_twisted_matrix_action] at K
  exact NZ (actual_twisted_kernel_trivial hk g p P D w K)

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_twisted_matrix_det_nonzero
