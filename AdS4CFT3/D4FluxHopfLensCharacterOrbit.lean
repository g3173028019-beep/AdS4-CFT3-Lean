import AdS4CFT3.D4FluxActualHopfChargeEvaluation
import AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Lens character arithmetic and genuine charged polynomial fields

Deck character q modulo k is exactly equality of exp(i q 2π/k).
The phase of the null vector index and the Fock weight must both
multiply the actual geometrical pullback. Thus the existing
polynomial coefficient mask is the correct geometric selection of
the deck character and not simply an abstract count. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfLensCharacterOrbit
open D4FluxActualHopfChargeEvaluation
open D4FluxActualHopfSphereRotation (hopf)
open D4FluxRaritaHopfNullClifford (spinWeight vectorWeight)
open D4FluxRaritaHopfPolynomialCharge (Ex monoWeight totalWeight selected)
open D4FluxRaritaHopfPolynomialCoordinates (substitute)
open D4FluxRaritaHopfPolynomialProjection (mask coeff_mask)
open D4FluxRaritaActualPolynomialOps (F P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MvPolynomial

def angle (k:ℕ):ℝ:=2*Real.pi/k
theorem deck_phase_iff {k:ℕ} (hk:0<k) (q m:ℤ):
    phase q (angle k)=phase m (angle k)↔(k:ℤ)∣q-m:=by
  have hK:(k:ℝ)≠0:=by positivity
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨j,h⟩
    have E:=congrArg Complex.im h
    simp [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,angle] at E
    have P:(q:ℝ)-(m:ℝ)=(k:ℝ)*(j:ℝ):=by
      field_simp at E
      linarith [E]
    exact ⟨j,by exact_mod_cast P⟩
  · rintro ⟨j,h⟩
    have E:q=m+(k:ℤ)*j:=by linarith
    refine ⟨j,?_⟩
    rw [E]
    push_cast [angle]
    field_simp
    <;>ring

def coefficientPhase (i:Axis) (c:Bool) (s:Ket) (e:Ex) (t:ℝ):ℂ:=
  phase (totalWeight c s e+vectorWeight i) t
def rotatedPolynomial (i:Axis) (t:ℝ) (f:F):F:=
  fun c s=>∑e∈(f c s).support,monomial e (coefficientPhase i c s e t*(f c s).coeff e)
theorem coeff_rotated (i:Axis) (t:ℝ) (f:F) (c:Bool) (s:Ket) (e:Ex):
    (rotatedPolynomial i t f c s).coeff e=coefficientPhase i c s e t*(f c s).coeff e:=by
  classical
  rw [rotatedPolynomial,MvPolynomial.coeff_sum]
  by_cases h:e∈(f c s).support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro j _ hj;simp [coeff_monomial,Ne.symm hj]
    · simp [h]
  · rw [notMem_support_iff.mp h,mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have ne:j≠e:=fun E=>h (E ▸ hj)
    simp [coeff_monomial,Ne.symm ne]
theorem charge_test_iff {k:ℕ} (hk:0<k) (m:ℤ) (i:Axis) (f:F):
    rotatedPolynomial i (angle k) f=(phase m (angle k)) • f↔
      selected (fun q=>(k:ℤ)∣q+vectorWeight i-m) f:=by
  constructor
  · intro H c s e he
    have E:=congrArg (fun x:F=>(x c s).coeff e) H
    simp only [coeff_rotated,Pi.smul_apply,MvPolynomial.coeff_smul,smul_eq_mul,coefficientPhase] at E
    exact (deck_phase_iff hk _ _).mp (mul_right_cancel₀ he E)
  · intro H
    funext c s;ext e
    simp only [coeff_rotated,Pi.smul_apply,MvPolynomial.coeff_smul,smul_eq_mul,coefficientPhase]
    by_cases he:(f c s).coeff e=0
    · simp [he]
    · rw [(deck_phase_iff hk _ _).mpr (H c s e he)]

theorem eval_rotated (i:Axis) (t:ℝ) (f:F) (c:Bool) (s:Ket) (n:Sphere):
    evalPoly (substitute (rotatedPolynomial i t f c s)) n=
      phase (spinWeight c s+vectorWeight i) t * evalPoly (substitute (f c s)) (hopf t n):=by
  rw [rotatedPolynomial]
  conv_rhs=>rw [MvPolynomial.as_sum (f c s)]
  simp only [map_sum,ContinuousMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e _
  rw [monomial_rotate]
  have E:(coefficientPhase i c s e t)=
      phase (spinWeight c s+vectorWeight i) t*phase (monoWeight e) t:=by
    rw [coefficientPhase,totalWeight,add_assoc,phase_add,mul_comm]
  rw [E]
  have Q:evalPoly (substitute (monomial e
      (phase (spinWeight c s+vectorWeight i) t*phase (monoWeight e) t*(f c s).coeff e))) n=
       (phase (spinWeight c s+vectorWeight i) t*phase (monoWeight e) t)*
        evalPoly (substitute (monomial e ((f c s).coeff e))) n:=by
    rw [←smul_eq_mul,←MvPolynomial.smul_monomial,map_smul,map_smul]
    rfl
  rw [Q,mul_assoc]
end D4FluxHopfLensCharacterOrbit
#print axioms AdS4CFT3.D4FluxHopfLensCharacterOrbit.deck_phase_iff
#print axioms AdS4CFT3.D4FluxHopfLensCharacterOrbit.charge_test_iff
#print axioms AdS4CFT3.D4FluxHopfLensCharacterOrbit.eval_rotated
