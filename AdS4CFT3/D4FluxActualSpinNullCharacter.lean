import AdS4CFT3.D4FluxActualSpinHarmonicDeckRank
import AdS4CFT3.D4FluxActualScalarSpinChargeCoupling

/-! # Actual physical Cartesian spinor deck condition in null coefficients

The checked genuine scalar Hopf pullback diagonalizes the
independent null polynomial monomials. Compute the coefficient
of the conjugated geometric pullback in the actual invertible
null polynomial basis and compare phases coefficientwise.
For each nonzero coefficient, equality of physical phases is
equivalent to divisibility of the precise integer total weight.
This is the bridge from actual finite physical spinor deck
families to an algebraically selected Dirac Clifford space.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinNullCharacter
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualScalarSpinChargeCoupling (scalarResidue residue)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualFormHopfPullback (polyRotate polyRotate_monomial)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

def toCart:F→ₗ[ℂ] F where
  toFun f c s:=polynomialTransform (f c s)
  map_add' f g:=by funext c s; exact map_add polynomialTransform _ _
  map_smul' a f:=by funext c s;exact map_smul polynomialTransform a _
def toNull:F→ₗ[ℂ] F where
  toFun f c s:=polynomialInverse (f c s)
  map_add' f g:=by funext c s; exact map_add polynomialInverse _ _
  map_smul' a f:=by funext c s;exact map_smul polynomialInverse a _
theorem null_cart (f:F):toNull (toCart f)=f:=by
  funext c s;exact poly_left _
theorem cart_null (f:F):toCart (toNull f)=f:=by
  funext c s;exact poly_right _
def cartEquiv:F≃ₗ[ℂ] F:=LinearEquiv.ofLinear toCart toNull
  (LinearMap.ext cart_null) (LinearMap.ext null_cart)

theorem exact_scalar_coefficient (t:ℝ) (f:P) (e:Axis→₀ℕ):
    (polynomialInverse (polyRotate t (polynomialTransform f))).coeff e=
      phase (polynomialWeight e) t*f.coeff e:=by
  induction f using MvPolynomial.induction_on' with
  | monomial u a=>
    have E:monomial u a=a • (monomial u 1:P):=by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [E,map_smul,map_smul,polyRotate_monomial,map_smul,map_smul,poly_left]
    simp only [MvPolynomial.coeff_smul,smul_eq_mul,coeff_monomial]
    by_cases Q:u=e
    · subst u;simp;ring
    · simp [Q,Ne.symm Q]
  | add f g hf hg=>
    simp only [map_add,MvPolynomial.coeff_add,hf,hg,mul_add]

theorem scalar_deck_iff {k:ℕ} (hk:0<k) (m:ℤ) (f:P):
    polyRotate (angle k) (polynomialTransform f)=
      phase m (angle k) • polynomialTransform f↔scalarResidue k m f:=by
  constructor
  · intro E e h
    have Q:=congrArg (fun r:P=>(polynomialInverse r).coeff e) E
    rw [exact_scalar_coefficient,map_smul,poly_left,MvPolynomial.coeff_smul,smul_eq_mul] at Q
    exact (deck_phase_iff hk (polynomialWeight e) m).mp (mul_right_cancel₀ h Q)
  · intro H
    have I:Function.Injective polynomialInverse:=by
      intro u v E
      have Q:=congrArg polynomialTransform E
      simpa only [poly_right] using Q
    apply I
    ext e
    rw [exact_scalar_coefficient,map_smul,poly_left,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases Z:f.coeff e=0
    · simp [Z]
    · rw [(deck_phase_iff hk _ _).mpr (H e Z)]

theorem null_physical_iff {k:ℕ} (hk:0<k) (m:ℤ) (f:F):
    selectedField k m (toCart f)↔residue k m f:=by
  constructor
  · intro H c s e h
    have E:polyRotate (angle k) (polynomialTransform (f c s))=
        phase (m-fockWeight c s) (angle k) • polynomialTransform (f c s):=H c s
    have Q:=(scalar_deck_iff hk (m-fockWeight c s) (f c s)).mp E e h
    unfold character
    rwa [show polynomialWeight e+fockWeight c s-m=polynomialWeight e-(m-fockWeight c s) by ring]
  · intro H c s
    apply (scalar_deck_iff hk (m-fockWeight c s) (f c s)).mpr
    intro e h
    have Q:=H c s e h
    unfold character at Q
    rwa [show polynomialWeight e-(m-fockWeight c s)=polynomialWeight e+fockWeight c s-m by ring]

theorem selected_physical_iff {k:ℕ} (hk:0<k) (m:ℤ) (f:F):
    selectedField k m f↔residue k m (toNull f):=by
  simpa only [cart_null] using null_physical_iff hk m (toNull f)

end D4FluxActualSpinNullCharacter
#print axioms AdS4CFT3.D4FluxActualSpinNullCharacter.selected_physical_iff
