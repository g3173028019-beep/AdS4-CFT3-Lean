import AdS4CFT3.MellinOddRROddSevenBarnesIntegrability
import AdS4CFT3.MellinOddRROddSevenActualGauss
import AdS4CFT3.MellinOddRROddSevenActualTail
/-!
# First-odd literal RR matching under one established Barnes theorem

The actual Wallis and positive Gauss tower, reciprocal
Gamma tail, finite Pfaff kernel identity and current finite
projector parity are all discharged in the preceding
modules. The Barnes expansion also entails actual contour
integrability. The sole remaining explicit analytic input
is the historically established Barnes resolvent theorem.
No RR OPE coefficient, fitted spectrum or tree-cut identity
is used as a premise.
-/
namespace AdS4CFT3.MellinOddRROddSevenClosedReadout
open Real
open MellinOddRROddAnalyticInputs (BarnesInput)
open MellinOddRROddSevenAbsoluteMatch (rawPrefactor normalizedDD tLine)
open MellinOddRROddSevenBarnesCrossing (normFactor angular)
open MellinOddRROddSevenSourceContour (literalJet)
open MellinOddRROddSevenTreeNormalization (cut)
noncomputable section

theorem all_even (B:BarnesInput):
    (∀y:ℝ,HasSum (MellinOddRROddSevenPoleCancellation.tail (tLine y))
      (-MellinOddRROddSevenPoleCancellation.actualSingle (tLine y))) ∧
    (∀n:ℕ,HasSum (literalJet n) (((rawPrefactor*normFactor)*(angular n:ℝ)):ℂ)) ∧
    (∀l:ℕ,normalizedDD (2*l)=(cut (2*l):ℝ)):=by
  exact MellinOddRROddSevenLiteralMatch.all_even
    MellinOddRROddSevenActualWallis.actual B MellinOddRROddSevenActualGauss.actual
    MellinOddRROddSevenActualTail.actual (MellinOddRROddSevenBarnesIntegrability.actual B)

#print axioms all_even
end
end AdS4CFT3.MellinOddRROddSevenClosedReadout
