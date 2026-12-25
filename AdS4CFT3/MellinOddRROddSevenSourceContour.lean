import AdS4CFT3.MellinOddRROddSevenAbsoluteMatch
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# Actual literal RR pole numerators on the physical angular contour

The surviving nonlocal kernel is obtained from the actual
complex extension of both independently extracted source
polynomials. The physical Mellin t line and the reflected
u line have the same denominator after y→−y. Their
Gamma factors then coincide literally with the two Barnes
kernels, with the exact original contour normalization.
-/
namespace AdS4CFT3.MellinOddRROddSevenSourceContour
open Real Finset MeasureTheory
open MellinOddRROddSevenPoleCancellation (N actualT actualU p)
open MellinOddRROddSevenPositiveColumns (positiveWeight)
open MellinOddRROddSevenGammaLadder (signed_ladder)
open MellinOddRROddSevenAbsoluteMatch (tLine radial radialResidue rawPrefactor rawJetTerm)
open MellinOddRROddSevenBarnesCrossing (ker ang)
open MellinOddRROddAnalyticInputs (barnesKernel)
noncomputable section

def z (y:ℝ):ℂ:=(7/4:ℂ)+y*Complex.I
def zbar (y:ℝ):ℂ:=(7/4:ℂ)-y*Complex.I

def gammaJet (n:ℕ) (y:ℝ):ℂ:=
  Complex.Gamma (z y)*Complex.Gamma (z y+n)*Complex.Gamma (zbar y)^2/(n.factorial:ℂ)

def literalWeight (k:ℕ):ℝ:=
  Gamma ((k:ℝ)+3/2)*Gamma ((k:ℝ)-1/2)/
    (Gamma ((k:ℝ)+1)*Gamma ((k:ℝ)+4))

/-- Evaluating each source numerator at its actual pole
removes precisely the polynomial quotient, whose sum has
already been checked. No replacement by a conjectural residue. -/
def tRem (k:ℕ):ℂ:=actualT (2*(N k:ℂ))
def uRem (k:ℕ):ℂ:=actualU (-3-2*(N k:ℂ))

theorem tRem_exact (k:ℕ):
    (literalWeight k:ℂ)*tRem k=(945/4:ℂ)*(π:ℂ)*(positiveWeight k:ℂ):=by
  unfold literalWeight tRem
  rw [signed_ladder,MellinOddRROddSevenPoleCancellation.source_T]
  have H:=congrArg (fun r:ℝ=>(r:ℂ)) (MellinOddRROddSevenPoleCancellation.weighted k)
  push_cast at H
  unfold p
  push_cast
  linear_combination (945/4:ℂ)*(π:ℂ)*H

theorem uRem_exact (k:ℕ):
    (literalWeight k:ℂ)*uRem k=(945/4:ℂ)*(π:ℂ)*(positiveWeight k:ℂ):=by
  unfold uRem
  rw [MellinOddRROddSevenPoleCancellation.source_U,
    show (-3:ℂ)-(-3-2*(N k:ℂ))=2*(N k:ℂ) by ring,
    ←MellinOddRROddSevenPoleCancellation.source_T]
  exact tRem_exact k

def tIntegrand (n k:ℕ) (y:ℝ):ℂ:=
  ((radial*radialResidue):ℂ)*(literalWeight k:ℂ)*tRem k/
    (tLine y-2*(N k:ℂ))*gammaJet n y

def uIntegrand (n k:ℕ) (y:ℝ):ℂ:=
  ((radial*radialResidue):ℂ)*(literalWeight k:ℂ)*uRem k/
    (-3-tLine y-2*(N k:ℂ))*gammaJet n y

theorem tIntegrand_exact (n k:ℕ) (y:ℝ):
    tIntegrand n k y=(rawPrefactor:ℂ)*(positiveWeight k:ℂ)*ker false n k y:=by
  unfold tIntegrand gammaJet ker barnesKernel rawPrefactor z zbar
  simp only [Bool.false_eq_true,ite_false]
  rw [MellinOddRROddSevenAbsoluteMatch.line]
  rw [show ((radial*radialResidue):ℂ)*(literalWeight k:ℂ)*tRem k=
    ((radial*radialResidue):ℂ)*((literalWeight k:ℂ)*tRem k) by ring,tRem_exact]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem uIntegrand_reflected (n k:ℕ) (y:ℝ):
    uIntegrand n k (-y)=(rawPrefactor:ℂ)*(positiveWeight k:ℂ)*ker true n k y:=by
  unfold uIntegrand gammaJet ker rawPrefactor z zbar
  simp only [ite_true]
  rw [MellinOddRROddSevenAbsoluteMatch.line_crossed]
  rw [show ((radial*radialResidue):ℂ)*(literalWeight k:ℂ)*uRem k=
    ((radial*radialResidue):ℂ)*((literalWeight k:ℂ)*uRem k) by ring,uRem_exact]
  push_cast
  have A:((7/4:ℂ)-(-(y:ℂ))*Complex.I)=7/4+y*Complex.I:=by ring
  have B:((7/4:ℂ)+(-(y:ℂ))*Complex.I)=7/4-y*Complex.I:=by ring
  have C:((7/4:ℂ)-(y:ℂ)*Complex.I+n)=7/4+n-y*Complex.I:=by ring
  rw [A,B,C]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def literalJet (n k:ℕ):ℂ:=(1/(2*π:ℂ))*
  ((∫y:ℝ,tIntegrand n k y)+(∫y:ℝ,uIntegrand n k y))

theorem literalJet_exact (n k:ℕ):literalJet n k=rawJetTerm n k:=by
  unfold literalJet rawJetTerm ang
  have U:(∫y:ℝ,uIntegrand n k y)=(∫y:ℝ,uIntegrand n k (-y)):=by
    exact (integral_neg_eq_self (uIntegrand n k) volume).symm
  rw [U]
  simp_rw [tIntegrand_exact,uIntegrand_reflected,integral_const_mul]
  ring

#print axioms tRem_exact
#print axioms uIntegrand_reflected
#print axioms literalJet_exact
end
end AdS4CFT3.MellinOddRROddSevenSourceContour
