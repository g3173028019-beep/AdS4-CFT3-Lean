import AdS4CFT3.D4FluxRaritaHopfPolynomialDirac
import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling

/-! # Exact pure-Fock selection for the true complex angular Dirac gradient

In an actual constant Weyl occupation ket, exactly one of the two
complex Clifford generators in each orthogonal plane is nonzero.
The four nonzero generators send this ket into distinct output
occupation kets. Thus, for a scalar polynomial times one ket, no
cancellation between the four active scalar derivatives is possible.
The ordinary monogenic condition is equivalent to vanishing of
those four derivatives. This holds for arbitrary complex scalar
polynomials, not only real gradient polynomials or a generic
representation-theoretic multiplicity argument.

The resulting criterion identifies exactly when one branch of the
scalar–Killing polarization Fischer map vanishes. It is a linear
angular statement and does not identify the nonlinear SUSY action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureFockDiracSelection
open D4FluxRaritaHopfNullClifford (active coefficient dual)
open D4FluxRaritaHopfPolynomialDirac (nullD null_apply liftSubst lift_injective D_intertwiner)
open D4FluxRaritaActualPolynomialOps (P F actual dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis D)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def ketField (b:Bool) (s:Ket) (f:P):F:=fun c t=>if c=b ∧ t=s then f else 0

def enabled (b:Bool) (s:Ket) (i:Axis):Bool:=active (!b) i (flip i s)

theorem flip_back : ∀(i:Axis)(s:Ket),flip i (flip i s)=s:=by decide

theorem enabled_exclusive : ∀(b:Bool)(s:Ket)(i:Axis),
    enabled b s (dual i)= !(enabled b s i):=by decide

theorem enabled_unique : ∀(b:Bool)(s:Ket)(i j:Axis),
    enabled b s i=true→enabled b s j=true→flip i s=flip j s→i=j:=by decide

theorem enabled_coeff (b:Bool) (s:Ket) (i:Axis):
    coefficient (!b) i (flip i s)≠0 ↔ enabled b s i=true:=by
  unfold coefficient enabled
  by_cases h:active (!b) i (flip i s)=true
  · simp [h]
    split_ifs <;> decide
  · simp [Bool.eq_false_iff.mpr h]

theorem ket_dirac_component (b:Bool) (s:Ket) (f:P) (t:Ket):
    nullD (ketField b s f) (!b) t=
      ∑i:Axis,if flip i t=s then C (coefficient (!b) i t:ℂ)*pderiv i f else 0:=by
  simp only [nullD,Finset.sum_apply,null_apply,dp_apply,ketField,Bool.not_not,true_and]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:flip i t=s <;>simp [h]

theorem ket_dirac_other (b:Bool) (s:Ket) (f:P):
    nullD (ketField b s f) b=0:=by
  funext t
  have E:(!b)≠b:=by cases b <;>decide
  simp [nullD,null_apply,dp_apply,ketField,E]

theorem term_zero_or_unique (b:Bool) (s:Ket) (f:P) (i j:Axis)
    (hi:enabled b s i=true) (hji:j≠i):
    (if flip j (flip i s)=s then C (coefficient (!b) j (flip i s):ℂ)*pderiv j f else 0)=0:=by
  by_cases h:flip j (flip i s)=s
  · rw [if_pos h]
    have F:flip j s=flip i s:=by simpa only [flip_back] using (congrArg (flip j) h).symm
    have T:enabled b s j≠true:=fun H=>hji (enabled_unique b s j i H hi F)
    have Z:coefficient (!b) j (flip i s)=0:=by
      rw [←F]
      exact not_ne_iff.mp (fun E=>T ((enabled_coeff b s j).mp E))
    simp [Z]
  · simp [h]

theorem read_enabled_derivative (b:Bool) (s:Ket) (f:P) (i:Axis)
    (hi:enabled b s i=true):
    nullD (ketField b s f) (!b) (flip i s)=
      C (coefficient (!b) i (flip i s):ℂ)*pderiv i f:=by
  rw [ket_dirac_component,Finset.sum_eq_single i]
  · rw [if_pos (flip_back i s)]
  · intro j _ hj
    exact term_zero_or_unique b s f i j hi hj
  · simp

/-- The exact null Dirac kernel on a single actual Weyl ket. -/
theorem null_dirac_iff (b:Bool) (s:Ket) (f:P):
    nullD (ketField b s f)=0↔∀i:Axis,enabled b s i=true→pderiv i f=0:=by
  constructor
  · intro H i hi
    have E:=read_enabled_derivative b s f i hi
    rw [H] at E
    have Cn:(C (coefficient (!b) i (flip i s):ℂ):P)≠0:=by
      intro Z
      have W:Int.cast (R:=ℂ) (coefficient (!b) i (flip i s))=0:=C_eq_zero.mp Z
      exact (enabled_coeff b s i).mpr hi (by exact_mod_cast W)
    exact (mul_eq_zero.mp E.symm).resolve_left Cn
  · intro H
    funext c t
    by_cases E:c=b
    · subst c
      exact congrFun (ket_dirac_other b s f) t
    · have J:c= !b:=by cases c <;>cases b <;>simp_all
      subst c
      rw [ket_dirac_component]
      apply Finset.sum_eq_zero
      intro i _
      by_cases F:flip i t=s
      · rw [if_pos F]
        have T:t=flip i s:=by rw [←F,flip_back]
        subst t
        by_cases A:enabled b s i=true
        · rw [H i A,mul_zero]
        · have Z:coefficient (!b) i (flip i s)=0:=
            not_ne_iff.mp (fun h=>A ((enabled_coeff b s i).mp h))
          simp [Z]
      · simp [F]

/-- Actual Cartesian scalar-polarized field, in the already checked
    invertible null-coordinates. -/
theorem actual_cartesian_selection (b:Bool) (s:Ket) (f:P):
    D actual (liftSubst (ketField b s f))=0↔
      ∀i:Axis,enabled b s i=true→pderiv i f=0:=by
  rw [D_intertwiner,←map_zero liftSubst,lift_injective.eq_iff,null_dirac_iff]

theorem monomial_derivative_iff (i:Axis) (e:Axis→₀ℕ):
    pderiv i (monomial e (1:ℂ))=0↔e i=0:=by
  rw [pderiv_monomial,one_mul,monomial_eq_zero]
  exact_mod_cast (show ((e i:ℂ)=0)↔e i=0 by exact_mod_cast (Iff.rfl : e i=0↔e i=0))

/-- The lower Fischer branch is absent precisely when every positive
    occupation of the scalar monomial lies in a Clifford annihilation
    direction of the given Weyl ket. -/
theorem actual_monomial_selection (b:Bool) (s:Ket) (e:Axis→₀ℕ):
    D actual (liftSubst (ketField b s (monomial e 1)))=0↔
      ∀i:Axis,enabled b s i=true→e i=0:=by
  rw [actual_cartesian_selection]
  simp only [monomial_derivative_iff]

end D4FluxActualPureFockDiracSelection
#print axioms AdS4CFT3.D4FluxActualPureFockDiracSelection.actual_cartesian_selection
#print axioms AdS4CFT3.D4FluxActualPureFockDiracSelection.actual_monomial_selection
