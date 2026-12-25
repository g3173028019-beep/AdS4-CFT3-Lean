import AdS4CFT3.MellinOddKKTwentyThreeActualOptical
/-!
# Exact earlier-spectrum evidence at odd labels

The complete sixth triangle is an archived actual source theorem
at arbitrary regular charge; the separately checked τ21/23 lower
charge extensions constitute the other input. The archived named
proofs are not replayed here. This explicit interface separates
completed new triangular source proofs from historical closure.
-/
namespace AdS4CFT3.MellinOddKKHigherOddArchive
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthTriangle (table)
open MellinOddKKTwentyOneAssembledSources (Earlier)

structure Archive where
  earlier : Earlier
  sixth : ∀b q l:ℕ,q+l≤6→spectrum (oddCharge b) q l=table (oddCharge b) q l

theorem Archive.at_charge (A:Archive) (b q l:ℕ) (h:q+l≤6):
    spectrum ((2*b+3:ℕ):ℚ) q l=table ((2*b+3:ℕ):ℚ) q l:=by
  simpa only [oddCharge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using A.sixth b q l h

theorem Archive.nine (A:Archive) (q l:ℕ) (h:q+l≤7):
    spectrum 9 q l=MellinOddKKTwentyThreeSourceGrid.next9 q l:=by
  apply MellinOddKKTwentyThreeNineSpectrum.physical _ q l h
  intro i j H
  exact A.at_charge 3 i j H

theorem Archive.seven (A:Archive) (q l:ℕ) (h:q+l≤8):
    spectrum 7 q l=MellinOddKKTwentyThreeSourceGrid.next7 q l:=
  MellinOddKKTwentyThreeSevenSpectrum.physical A.earlier q l h

theorem Archive.five (A:Archive) (q l:ℕ) (h:q+l≤9):
    spectrum 5 q l=MellinOddKKTwentyThreeSourceGrid.next5 q l:=
  MellinOddKKTwentyThreeProjected5Spectrum.physical A.earlier q l h

theorem Archive.three (A:Archive) (q l:ℕ) (h:q+l≤10):
    spectrum 3 q l=MellinOddKKTwentyThreeSourceGrid.next3 q l:=
  MellinOddKKTwentyThreeProjected3Spectrum.physical A.earlier q l h

#print axioms Archive.nine
end AdS4CFT3.MellinOddKKHigherOddArchive
