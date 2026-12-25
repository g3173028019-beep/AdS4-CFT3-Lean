import AdS4CFT3.D4FluxActualScalarCubicHopfSelection
import AdS4CFT3.D4FluxActualSpinNullCharacter

/-! # Exact scalar continuous charge test in actual complex null coordinates

The genuine geometric Hopf eigencondition on a Cartesian scalar
polynomial is equivalent to every nonzero coefficient in its inverse
null coordinates carrying the same integer weight. This identifies
the continuous charges used in the actual scalar cubic conservation
law with the existing explicit Hopf monomial labels. Testing only the
deck generator is weaker and gives precisely the integer congruence
condition, using the previous exact scalar deck character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge angle deck_phase_iff)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualSpinNullCharacter (exact_scalar_coefficient)
open D4FluxActualScalarCubicHopfSelection (Charged)
open scoped InnerProductSpace
open MvPolynomial
def WeightSupport (q:ℤ) (f:P):Prop:=∀e:Axis→₀ℕ,f.coeff e≠0→polynomialWeight e=q
theorem phase_distinguishes (q r:ℤ) (H:∀t:ℝ,phase q t=phase r t):q=r:=by
  by_contra ne
  let t:ℝ:=Real.pi/(q-r:ℤ)
  have N:((q-r:ℤ):ℂ)≠0:=by exact_mod_cast (sub_ne_zero.mpr ne)
  have N':(q:ℂ)-(r:ℂ)≠0:=by simpa only [Int.cast_sub] using N
  have E:phase (q-r) t= -1:=by
    unfold phase t
    rw [show Complex.I*((q-r:ℤ):ℂ)*((Real.pi/(q-r:ℤ):ℝ):ℂ)=
      (Real.pi:ℂ)*Complex.I by push_cast;field_simp [N,N'] <;> ring]
    exact Complex.exp_pi_mul_I
  have F:phase (q-r) t=1:=by
    rw [show q-r= -r+q by omega,phase_add_charge,H t,phase_reciprocal]
  rw [F] at E
  norm_num at E
theorem exact_null_charge (q:ℤ) (f:P):
    Charged q (polynomialTransform f)↔WeightSupport q f:=by
  constructor
  · intro H e he
    apply phase_distinguishes
    intro t
    have E:=congrArg (fun p:P=>(polynomialInverse p).coeff e) (H t)
    rw [exact_scalar_coefficient,map_smul,poly_left,MvPolynomial.coeff_smul,smul_eq_mul] at E
    exact mul_right_cancel₀ he E
  · intro H t
    have I:Function.Injective polynomialInverse:=by
      intro p q E
      have F:=congrArg polynomialTransform E
      simpa only [poly_right] using F
    apply I
    ext e
    rw [exact_scalar_coefficient,map_smul,poly_left,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases Z:f.coeff e=0
    · simp [Z]
    · rw [H e Z]
theorem exact_actual_charge (q:ℤ) (f:P):
    Charged q f ↔ WeightSupport q (polynomialInverse f):=by
  simpa only [poly_right] using exact_null_charge q (polynomialInverse f)
theorem nonzero_charge_deck {q m:ℤ} {k:ℕ} (hk:0<k) {f:P}
    (hf:Charged q f) (hn:f≠0):
    polyRotate (angle k) f=phase m (angle k) • f ↔ (k:ℤ)∣q-m:=by
  rw [hf (angle k),←deck_phase_iff hk]
  constructor
  · intro E
    exact smul_left_injective ℂ hn E
  · intro E;rw [E]
theorem exact_angular_selection_from_labels {a b c:ℕ} {q r s:ℤ} {f g h:P}
    (hf:scalarHarmonic a f) (hg:scalarHarmonic b g) (hh:scalarHarmonic c h)
    (F:WeightSupport q (polynomialInverse f))
    (G:WeightSupport r (polynomialInverse g))
    (H:WeightSupport s (polynomialInverse h))
    (E:a+b<c ∨ a+c<b ∨ b+c<a ∨ (a+b+c)%2≠0 ∨ q+r≠s):
    inner ℂ (scalarRep h) (scalarRep (f*g))=0:=
  D4FluxActualScalarCubicHopfSelection.actual_cubic_combined_selection hf hg hh
    ((exact_actual_charge q f).mpr F) ((exact_actual_charge r g).mpr G)
    ((exact_actual_charge s h).mpr H) E
end AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
#print axioms AdS4CFT3.D4FluxActualScalarChargeCubicDictionary.exact_null_charge
#print axioms AdS4CFT3.D4FluxActualScalarChargeCubicDictionary.exact_angular_selection_from_labels
