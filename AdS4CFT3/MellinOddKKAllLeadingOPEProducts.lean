import AdS4CFT3.MellinOddKKRationalThresholdCoefficients
import AdS4CFT3.MellinOddKKLeadingPrintedNormalization
/-!
# Whole physical odd-charge leading Einstein OPE row from independent data

This endpoint joins the absolute *source-subtracted* tree spectrum
to the separately transcribed ACR ancillary at every physical spin,
not merely the unamputated angular source. The intermediate result
at all rational p>1 is an analytic extension, not a statement that
the ABJM charge spectrum is continuous.
-/
namespace AdS4CFT3.MellinOddKKAllLeadingOPEProducts
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKLeadingPrintedNormalization (p printed gravity)
open MellinOddKKPrimaryWardGammaRatio (core amplitude)
noncomputable section

open MellinOddKKRationalThresholdCoefficients (threshold)

theorem source_vs_printed (b l:ℕ):gravity b*spectrum (p b) 0 l= -printed b (2*l):=by
  have P:1<p b:=by unfold p;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [threshold P,MellinOddKKLeadingPrintedNormalization.signed]

#print axioms source_vs_printed
end
end AdS4CFT3.MellinOddKKAllLeadingOPEProducts
