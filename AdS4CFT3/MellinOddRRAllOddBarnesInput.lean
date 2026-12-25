import AdS4CFT3.MellinOddRRAllOddBarnesOuterCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# Exact historical Barnes resolvent input at every odd RR shell

This is the same previously derived generic historical
MellinOddGravityBarnes.measure theorem, specialized to
the physical s=7+2r line, a=A(r)/2 and x=k+r+4.
The input is an ordinary analytic Gamma integral identity,
not an assumption of any CFT or RR OPE coefficient.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesInput
open Real MeasureTheory
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesOuterCore (A V)
noncomputable section

def z (r:ℕ) (y:ℝ):ℂ:=(r:ℂ)/2+7/4+y*Complex.I
def zbar (r:ℕ) (y:ℝ):ℂ:=(r:ℂ)/2+7/4-y*Complex.I
def X (r k:ℕ):ℚ:=(k:ℚ)+r+4

def kernel (r n k:ℕ) (y:ℝ):ℂ:=
  Complex.Gamma (z r y)*Complex.Gamma (z r y+n)*Complex.Gamma (zbar r y)^2/
    ((X r k:ℂ)-z r y)

def coefficient (r n k j:ℕ):ℝ:=V r n j/(poch (X r k) (j+1):ℝ)

def Input : Prop := ∀r n k:ℕ,
  Summable (coefficient r n k) ∧
  (1/(2*π:ℂ))*(∫y:ℝ,kernel r n k y)=((∑'j,coefficient r n k j:ℝ):ℂ)

end
end AdS4CFT3.MellinOddRRAllOddBarnesInput
