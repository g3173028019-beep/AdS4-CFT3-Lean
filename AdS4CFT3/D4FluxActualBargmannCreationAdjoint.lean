import AdS4CFT3.D4FluxActualBargmannGramLinearity
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Actual diagonal Gaussian creation/annihilation adjoint

In the genuine 4N-coordinate product Gaussian polynomial
model multiplication by a coordinate is adjoint to its
actual Cartesian complex derivative. This follows from the
exact factorial Gram, including vanishing derivative at
zero occupation and every off-diagonal matrix element.
No adjoint is postulated in the interacting ABJM Hilbert
space. These are operational ladder identities within the
explicit model and will give actual dressed trace adjoints. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannCreationAdjoint
open MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualCartesianBargmannMonomials (factorialNorm)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannGramLinearity (gram_monomial gram_sum_left gram_sum_right)
variable {N:ℕ}
theorem factorial_step (d:ActualExponent N) (i:Slot N):
    factorialNorm (d+Finsupp.single i 1)=(d i+1)*factorialNorm d:=by
  classical
  unfold factorialNorm
  have H(j:Slot N):((d+Finsupp.single i 1:ActualExponent N) j).factorial=
      (if j=i then d i+1 else 1)*(d j).factorial:=by
    by_cases Z:j=i
    · subst j;simp [Finsupp.add_apply,Nat.factorial_succ]
    · simp [Finsupp.add_apply,Finsupp.single_apply,Z,Ne.symm Z]
  simp_rw [H,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq'];simp
theorem creation_monomial (i:Slot N) (d:ActualExponent N) (a:ℂ):
    X i*monomial d a=monomial (d+Finsupp.single i 1) a:=by
  rw [X,monomial_mul_monomial,one_mul,add_comm]
theorem derivative_zero_occupation (i:Slot N) (e:ActualExponent N) (b:ℂ) (h:e i=0):
    pderiv i (monomial e b)=0:=by rw [pderiv_monomial,h,Nat.cast_zero,mul_zero,monomial_zero]
theorem monomial_adjoint (i:Slot N) (d e:ActualExponent N) (a b:ℂ):
    gram (X i*monomial d a) (monomial e b)=
      gram (monomial d a) (pderiv i (monomial e b)):=by
  rw [creation_monomial,gram_monomial,pderiv_monomial,gram_monomial]
  by_cases H:e i=0
  · have Z:d+Finsupp.single i 1≠e:=by
      intro E
      have F:=congrArg (fun z:ActualExponent N=>z i) E
      simp [Finsupp.add_apply,H] at F
    simp [H,Z]
  · have E:d+Finsupp.single i 1=e↔d=e-Finsupp.single i 1:=by
      constructor
      · intro h;rw [←h,add_tsub_cancel_right]
      · intro h;rw [h,Finsupp.sub_add_single_one_cancel H]
    by_cases Z:d+Finsupp.single i 1=e
    · have T:=E.mp Z
      rw [if_pos Z,if_pos T,factorial_step,←Z]
      simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    · have J:d≠e-Finsupp.single i 1:=fun V=>Z (E.mpr V)
      simp [Z,J]
theorem actual_coordinate_adjoint (i:Slot N) (F G:Polys N):
    gram (X i*F) G=gram F (pderiv i G):=by
  conv_lhs=>rw [F.as_sum,G.as_sum,Finset.mul_sum,gram_sum_left]
  conv_rhs=>rw [F.as_sum,G.as_sum,map_sum,gram_sum_left]
  apply Finset.sum_congr rfl
  intro d hd
  rw [gram_sum_right,gram_sum_right]
  exact Finset.sum_congr rfl (fun e _=>monomial_adjoint i d e _ _)
theorem coordinate_commutator (i j:Slot N) (F:Polys N):
    pderiv i (X j*F)-X j*pderiv i F=if i=j then F else 0:=by
  rw [pderiv_mul,add_sub_cancel_right]
  by_cases h:i=j
  · subst j;simp
  · simp [h,pderiv_X_of_ne]
theorem coordinate_number_eigen (i:Slot N) (e:ActualExponent N) (a:ℂ):
    X i*pderiv i (monomial e a)=e i • monomial e a:=X_mul_pderiv_monomial
end AdS4CFT3.D4FluxActualBargmannCreationAdjoint
#print axioms AdS4CFT3.D4FluxActualBargmannCreationAdjoint.actual_coordinate_adjoint
#print axioms AdS4CFT3.D4FluxActualBargmannCreationAdjoint.coordinate_commutator
