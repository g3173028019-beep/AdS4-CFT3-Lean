import AdS4CFT3.MellinOddRRAllOddAbsoluteNormalization
import AdS4CFT3.MellinOddRRAllOddCrossedJets
import AdS4CFT3.MellinOddRRAllOddGammaLadder
import AdS4CFT3.MellinOddRRAllOddCancellation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# Literal RR nonlocal source-to-contour jets at every odd twist

The original single and double source was reduced by
the exact infinite polynomial cancellation. The remaining
actual pole numerator is evaluated at t=2k+3. Its
absolute Gamma ladder and both original t/u contours
are connected to the current angular kernel, including
the reflected real integration line. No primary OPE
or descendant coefficient is used in this calculation.
-/
namespace AdS4CFT3.MellinOddRRAllOddSourceContour
open Real Finset MeasureTheory
open MellinOddRRAllOddPolynomialQuotient (s w p actualT actualU)
open MellinOddRRAllOddBarnesInput (Input X kernel z zbar)
open MellinOddRRAllOddBarnesCrossingKernel (ker)
open MellinOddRRAllOddNonlocalWeight (residualWeight pole)
open MellinOddRRAllOddGammaLadder (gammaWeight)
open MellinOddRRAllOddAbsoluteNormalization (radial contour rawPrefactor amplitudeScale ddFactor)
open MellinOddRRAllOddCrossedJets (jet angular)
noncomputable section

def tLine (r:ℕ) (y:ℝ):ℂ:=((4:ℂ)-(s r:ℂ))/2+2*y*Complex.I

theorem line (r k:ℕ) (y:ℝ):
    tLine r y-(w k:ℂ)= -2*((X r k:ℂ)-z r y):=by
  unfold tLine s w X z
  push_cast;ring

theorem line_cross (r k:ℕ) (y:ℝ):
    (MellinOddRRAllOddPolynomialQuotient.z (s r):ℂ)-tLine r y-(w k:ℂ)=
      -2*((X r k:ℂ)-zbar r y):=by
  unfold tLine s w X zbar MellinOddRRAllOddPolynomialQuotient.z
  push_cast;ring

theorem z_reflect (r:ℕ) (y:ℝ):z r (-y)=zbar r y:=by unfold z zbar;push_cast;ring
theorem zbar_reflect (r:ℕ) (y:ℝ):zbar r (-y)=z r y:=by unfold z zbar;push_cast;ring

def gammaJet (r n:ℕ) (y:ℝ):ℂ:=
  Complex.Gamma (z r y)*Complex.Gamma (z r y+n)*Complex.Gamma (zbar r y)^2/(n.factorial:ℂ)

def tRem (r k:ℕ):ℂ:=actualT (s r) (w k:ℂ)
def uRem (r k:ℕ):ℂ:=actualU (s r) ((MellinOddRRAllOddPolynomialQuotient.z (s r):ℂ)-(w k:ℂ))

theorem tRem_exact (r k:ℕ):
    (gammaWeight r k:ℂ)*tRem r k=(π:ℂ)*(residualWeight r k:ℂ):=by
  unfold tRem residualWeight
  rw [MellinOddRRAllOddGammaLadder.actual,MellinOddRRAllOddPolynomialQuotient.actual_T,
    ←MellinOddRRAllOddNonlocalWeight.pole_complex]
  push_cast
  ring

theorem uRem_exact (r k:ℕ):
    (gammaWeight r k:ℂ)*uRem r k=(π:ℂ)*(residualWeight r k:ℂ):=by
  unfold uRem
  rw [MellinOddRRAllOddPolynomialQuotient.actual_U,
    show (MellinOddRRAllOddPolynomialQuotient.z (s r):ℂ)-
      ((MellinOddRRAllOddPolynomialQuotient.z (s r):ℂ)-(w k:ℂ))=(w k:ℂ) by ring,
    ←MellinOddRRAllOddPolynomialQuotient.actual_T]
  exact tRem_exact r k

def tIntegrand (r n k:ℕ) (y:ℝ):ℂ:=
  ((radial r*contour r):ℂ)*(gammaWeight r k:ℂ)*tRem r k/
    (tLine r y-(w k:ℂ))*gammaJet r n y

def uIntegrand (r n k:ℕ) (y:ℝ):ℂ:=
  ((radial r*contour r):ℂ)*(gammaWeight r k:ℂ)*uRem r k/
    ((MellinOddRRAllOddPolynomialQuotient.z (s r):ℂ)-tLine r y-(w k:ℂ))*gammaJet r n y

theorem tIntegrand_exact (r n k:ℕ) (y:ℝ):
    tIntegrand r n k y=(rawPrefactor r:ℂ)*(residualWeight r k:ℂ)*ker false r n k y:=by
  unfold tIntegrand gammaJet ker kernel rawPrefactor
  simp only [Bool.false_eq_true,ite_false]
  rw [line,show ((radial r*contour r):ℂ)*(gammaWeight r k:ℂ)*tRem r k=
    ((radial r*contour r):ℂ)*((gammaWeight r k:ℂ)*tRem r k) by ring,tRem_exact]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem uIntegrand_reflected (r n k:ℕ) (y:ℝ):
    uIntegrand r n k (-y)=(rawPrefactor r:ℂ)*(residualWeight r k:ℂ)*ker true r n k y:=by
  unfold uIntegrand gammaJet ker rawPrefactor
  simp only [ite_true]
  rw [line_cross,show ((radial r*contour r):ℂ)*(gammaWeight r k:ℂ)*uRem r k=
    ((radial r*contour r):ℂ)*((gammaWeight r k:ℂ)*uRem r k) by ring,uRem_exact,
    z_reflect,zbar_reflect]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def literalJet (r n k:ℕ):ℂ:=(1/(2*π:ℂ))*
  ((∫y:ℝ,tIntegrand r n k y)+(∫y:ℝ,uIntegrand r n k y))

theorem literalJet_exact (r n k:ℕ):
    literalJet r n k=(rawPrefactor r:ℂ)*(jet false r n k+jet true r n k):=by
  unfold literalJet jet
  rw [←integral_neg_eq_self (uIntegrand r n k) volume]
  simp_rw [tIntegrand_exact,uIntegrand_reflected,integral_const_mul]
  ring

def physicalJet (r n k:ℕ):ℂ:=((2*amplitudeScale:ℝ):ℂ)*literalJet r n k
def physicalRow (r n:ℕ):ℚ:=ddFactor r*angular r n

theorem raw_sum (B:Input) (r n:ℕ):
    HasSum (literalJet r n) (((rawPrefactor r:ℂ)*π)*(angular r n:ℂ)):=by
  have H:=(MellinOddRRAllOddCrossedJets.actual B r n).mul_left (rawPrefactor r:ℂ)
  rw [←mul_assoc] at H
  exact H.congr_fun (literalJet_exact r n)

theorem physical_sum (B:Input) (r n:ℕ):
    HasSum (physicalJet r n) (physicalRow r n:ℂ):=by
  have H:=(raw_sum B r n).mul_left ((2*amplitudeScale:ℝ):ℂ)
  have E:((2*amplitudeScale:ℝ):ℂ)*(((rawPrefactor r:ℂ)*π)*(angular r n:ℂ))=(physicalRow r n:ℂ):=by
    unfold physicalRow
    have T:=congrArg (fun x:ℝ=>(x:ℂ))
      (MellinOddRRAllOddAbsoluteNormalization.dd_exact r (angular r n))
    push_cast at T
    push_cast
    linear_combination T
  rw [E] at H
  exact H

#print axioms physical_sum
end
end AdS4CFT3.MellinOddRRAllOddSourceContour
