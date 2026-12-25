import AdS4CFT3.M2DunklFiniteOrderedRadialStates
/-! # Reversal removes all ordering dependence in the derivative terms
For a spherical test state, the sum of a two-momentum word and its
reverse has derivative coefficients determined solely by the product
AᵢBᵢCᵢ. Its ordering dependence is entirely of multiplication type.
The identity is exact for arbitrary rank, all complex c and arbitrary
Weyl-covariant colored polynomials, without patchwise rationality. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem paired_exchange_telescopes (A B K:ColorWave N)(a:ColorCovariant A)(k:ColorCovariant K)
    (i j:Fin N):
    (A i*B i)*delta i j (K i)+(K i*B i)*delta i j (A i)+
      A j*delta i j (B i*K i)+K j*delta i j (B i*A i)=
        2*delta i j (A i*B i*K i):=by
  have left:=delta_twisted_product i j (B i*K i) (A i)
  have right:=delta_twisted_product i j (B i*A i) (K i)
  rw [a] at left;rw [k] at right
  rw [show (B i*K i)*A i=A i*B i*K i by ring] at left
  rw [show (B i*A i)*K i=A i*B i*K i by ring] at right
  linear_combination -left-right

theorem full_reversed_gradient (c:ℂ)(A B K:ColorWave N)(a:ColorCovariant A)(k:ColorCovariant K)
    (i:Fin N):
    gradientCoefficient c A B K i+gradientCoefficient c K B A i=
      2*D c i (A i*B i*K i):=by
  have sumrow:=Finset.sum_congr (s₁:=(@univ (Fin N) _)) rfl fun j _=>paired_exchange_telescopes A B K a k i j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sumrow
  simp only [gradientCoefficient,action_at,pderiv_mul]
  linear_combination -C c*sumrow

def kineticDrift (c:ℂ)(K:ColorWave N)(P:Wave N):Wave N:=
  (∑i:Fin N,K i*D c i (D c i P))+(∑i:Fin N,D c i (K i)*D c i P)

theorem kinetic_field_congr (c:ℂ){K J:ColorWave N}(h:∀i,K i=J i)(P:Wave N):
    kineticDrift c K P=kineticDrift c J P:=by rw [show K=J from funext h]

theorem reversal_all_states (c:ℂ)(A B K:ColorWave N)
    (a:ColorCovariant A)(b:ColorCovariant B)(k:ColorCovariant K)(P:Wave N)(s:P.IsSymmetric):
    orderedSecond c A B K P+orderedSecond c K B A P=
      (orderConstant c A B K+orderConstant c K B A)*P+
        2*kineticDrift c (fun i=>A i*B i*K i) P:=by
  rw [full_ordered_action c A B K b k P s,full_ordered_action c K B A b a P s]
  have same(i:Fin N):K i*B i*A i=A i*B i*K i:=by ring
  have row:(∑i:Fin N,gradientCoefficient c A B K i*D c i P)+
        (∑i:Fin N,gradientCoefficient c K B A i*D c i P)=
      2*(∑i:Fin N,D c i (A i*B i*K i)*D c i P):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [←add_mul,full_reversed_gradient c A B K a k i];ring
  simp only [same,kineticDrift];linear_combination row

/-- Any two self-adjointly paired placements with the same coordinate
product differ by multiplication with their measured value on 1. -/
theorem ordering_difference_is_scalar (c:ℂ)(A B K U V W:ColorWave N)
    (a:ColorCovariant A)(b:ColorCovariant B)(k:ColorCovariant K)
    (u:ColorCovariant U)(v:ColorCovariant V)(w:ColorCovariant W)
    (prod:∀i,A i*B i*K i=U i*V i*W i)(P:Wave N)(s:P.IsSymmetric):
    (orderedSecond c A B K P+orderedSecond c K B A P)-
      (orderedSecond c U V W P+orderedSecond c W V U P)=
      ((orderedSecond c A B K 1+orderedSecond c K B A 1)-
        (orderedSecond c U V W 1+orderedSecond c W V U 1))*P:=by
  rw [reversal_all_states c A B K a b k P s,reversal_all_states c U V W u v w P s,
    kinetic_field_congr c prod P]
  simp only [←constant_is_value];ring

#print axioms full_reversed_gradient
#print axioms ordering_difference_is_scalar
end AdS4CFT3.M2DunklFinite
