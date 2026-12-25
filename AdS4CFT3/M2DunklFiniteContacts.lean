import AdS4CFT3.M2DunklFiniteDifference
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
/-! # All-rank Dunkl–coordinate contacts of the protected polynomial model
D_i=∂_i−c Σ_j (1−s_ij)/(x_i−x_j) is implemented on ordinary
polynomials; s_ii is omitted by the zero divided operator. The
commutator has a reflected wavefunction on its off-diagonal color,
not just a numerical Cartan matrix. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def D (c:ℂ)(i:Fin N):Wave N→ₗ[ℂ]Wave N:=
  (pderiv i).toLinearMap-c • ∑j:Fin N,delta i j

theorem action_at (c:ℂ)(i:Fin N)(P:Wave N):
    D c i P=pderiv i P-C c*∑j:Fin N,delta i j P:=by
  change pderiv i P-c • ((∑j:Fin N,delta i j) P)=_
  rw [LinearMap.sum_apply,Algebra.smul_def];rfl

theorem diagonal_jump (i:Fin N)(P:Wave N):
    (∑j:Fin N,C (coordinateJump i j i)*exchange i j P)=∑j∈univ.erase i,exchange i j P:=by
  rw [←Finset.sum_erase_add _ _ (mem_univ i)]
  simp only [coordinateJump,ite_true,map_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl;intro j mem
  have ne:j≠i:=(Finset.mem_erase.mp mem).1
  simp [ne,Ne.symm ne]

theorem off_diagonal_jump {i a:Fin N}(ne:i≠a)(P:Wave N):
    (∑j:Fin N,C (coordinateJump i j a)*exchange i j P)= -exchange i a P:=by
  rw [Finset.sum_eq_single a]
  · simp [coordinateJump,ne,Ne.symm ne]
  · intro j _ ja
    by_cases ji:i=j <;>simp [coordinateJump,ne,Ne.symm ne,ja,Ne.symm ja,ji]
  · simp

theorem contact_poly (c:ℂ)(i a:Fin N)(P:Wave N):
    D c i (X a*P)-X a*D c i P=
      (if i=a then P else 0)-C c*∑j:Fin N,C (coordinateJump i j a)*exchange i j P:=by
  rw [action_at,action_at,pderiv_mul,pderiv_X,Pi.single_apply]
  simp only [delta_twisted_product,delta_generator,Finset.sum_add_distrib,←Finset.mul_sum]
  by_cases eq:i=a
  · subst a;simp;ring
  · simp [eq,Ne.symm eq];ring

theorem actual_coordinate_contact (c:ℂ)(i a:Fin N)(P:Wave N):
    D c i (X a*P)-X a*D c i P=
      if i=a then P-C c*∑j∈univ.erase i,exchange i j P else C c*exchange i a P:=by
  rw [contact_poly]
  by_cases eq:i=a
  · subst a;simp only [ite_true,diagonal_jump]
  · simp only [if_neg eq,off_diagonal_jump eq];ring

theorem acts_on_invariants (c:ℂ)(i:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    D c i P=pderiv i P:=by
  rw [action_at]
  have zero (j:Fin N):delta i j P=0:=annihilates_symmetric i j P (inv (Equiv.swap i j))
  simp [zero]

theorem gradient_permuted (i j:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    exchange i j (pderiv i P)=pderiv j P:=by
  have h:=pderiv_rename (Equiv.swap i j).injective i P
  rw [Equiv.swap_apply_left,inv] at h;exact h.symm

/-- On symmetric polynomials the pole numerator of the radial
second derivative is precisely the difference of true gradients. -/
theorem radial_gradient_numerator (i j:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    separation i j*delta i j (pderiv i P)=pderiv i P-pderiv j P:=by
  change separation i j*divided i j (pderiv i P)=_
  rw [divisible_identity,gradient_permuted i j P inv]

def radialLaplacian (c:ℂ)(P:Wave N):Wave N:=∑i:Fin N,D c i (D c i P)

theorem genuine_radial_laplacian (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    radialLaplacian c P=(∑i:Fin N,pderiv i (pderiv i P))-
      C c*(∑i:Fin N,∑j:Fin N,delta i j (pderiv i P)):=by
  simp only [radialLaplacian,acts_on_invariants c _ P inv,action_at,Finset.sum_sub_distrib,←Finset.mul_sum]

#print axioms actual_coordinate_contact
#print axioms radial_gradient_numerator
#print axioms genuine_radial_laplacian
end AdS4CFT3.M2DunklFinite

