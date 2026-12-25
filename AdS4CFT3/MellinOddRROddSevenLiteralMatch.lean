import AdS4CFT3.MellinOddRROddSevenSourceContour
import AdS4CFT3.MellinOddRROddSevenActualParity
import AdS4CFT3.MellinOddRROddSevenActualContourPfaff
/-!
# Complete independently extracted first-odd RR source-to-spin readout

The original source coefficient projection, signed
polynomial removal, literal contour remainder, integrated
Barnes row and exact finite collinear inverse are connected.
The historical analytic inputs are now reduced to Wallis,
Gauss, the Barnes resolvent expansion, the Gamma-tail series,
and ordinary integrability of the actual contour.
The physical normalization is separate from the raw RR source.
-/
namespace AdS4CFT3.MellinOddRROddSevenLiteralMatch
open Real MeasureTheory
open MellinOddRROddAnalyticInputs (WallisInput GaussInput BarnesInput)
open MellinOddRROddSevenBarnesTower (TailInput)
open MellinOddRROddSevenBarnesCrossing (ker angular normFactor)
open MellinOddRROddSevenAbsoluteMatch (rawPrefactor normalizedDD tLine)
open MellinOddRROddSevenSourceContour (literalJet)
open MellinOddRROddSevenTreeNormalization (cut)
noncomputable section

/-- Literal surviving source angular jets, rather than a
candidate angular row, sum to the actual projected data. -/
theorem jets (B:BarnesInput) (G:GaussInput) (T:TailInput)
    (I:∀n k:ℕ,Integrable (ker false n k)) (n:ℕ):
    HasSum (literalJet n) (((rawPrefactor*normFactor)*(angular n:ℝ)):ℂ):=by
  apply (MellinOddRROddSevenAbsoluteMatch.rawJet_summed B G T
    (MellinOddRROddSevenActualContourPfaff.contour I) n).congr_fun
  intro k
  exact MellinOddRROddSevenSourceContour.literalJet_exact n k

theorem all_even (W:WallisInput) (B:BarnesInput) (G:GaussInput)
    (T:TailInput) (I:∀n k:ℕ,Integrable (ker false n k)):
    (∀y:ℝ,HasSum (MellinOddRROddSevenPoleCancellation.tail (tLine y))
      (-MellinOddRROddSevenPoleCancellation.actualSingle (tLine y))) ∧
    (∀n:ℕ,HasSum (literalJet n) (((rawPrefactor*normFactor)*(angular n:ℝ)):ℂ)) ∧
    (∀l:ℕ,normalizedDD (2*l)=(cut (2*l):ℝ)):=by
  have H:=MellinOddRROddSevenAbsoluteMatch.first_odd_match W B G T
    (MellinOddRROddSevenActualContourPfaff.contour I) MellinOddRROddSevenActualParity.actual
  exact ⟨H.1,jets B G T I,H.2.2⟩

#print axioms all_even
end
end AdS4CFT3.MellinOddRROddSevenLiteralMatch
