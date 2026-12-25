import AdS4CFT3.MellinOddKKTwist29SpinningEinsteinCut
import AdS4CFT3.MellinOddKKTwist27NamedArchiveCut
import AdS4CFT3.MellinOddKKTwist29NormalizedP3Grid
import AdS4CFT3.MellinOddKKSpinningGammaDictionary
/-!
# Named archive instantiation for the extended odd mixed cut and spin wedge

The prior historical source and normalized-candidate exports are
named exactly as archived. This file is intentionally separate from
the newly executable conditional cut, so a cloud artifact reset
does not force re-evaluation of previously verified numerical rows.
The remaining Archive input is the existing lower-ray physical
source interface; it is not an assumed answer for τ=29.
-/
namespace AdS4CFT3.MellinOddKKTwist29NamedArchiveCut
open Finset
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKTwist27NamedArchiveCut (earlier savedRows savedPieces)
open MellinOddKKTwist29Charge15Spectrum (Higher)
open MellinOddKKTwist29NormalizedP3ArchivedConversionBridge (SavedConversion)
open MellinOddKKFiniteTwistCutFrame (tree loop gravity charge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKTwist29Measure (share readout)
open MellinOddKKFiniteTwistWardUnits (Inputs)
open MellinOddKKFastClosedTower (evaluate)
noncomputable section

theorem conversion : SavedConversion :=
  MellinOddKKTwist29NormalizedP3Grid.conversion

theorem higher (old:Archive) : Higher :=by
  intro b B0 B1 q l Q
  exact old.sixth b q l Q

theorem source (old:Archive) {m l b:ℕ} (D:m+l≤13) (B:b≤m):
    spectrum (oddCharge b) (m-b) l=readout b (m-b) l:=
  MellinOddKKTwist29SpinWedge.source (earlier old) savedRows savedPieces conversion (higher old) D B

theorem real_source (old:Archive) {m l b:ℕ} (D:m+l≤13) (B:b≤m)
    {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A):
    A b (m-b) l=(gravity b:ℝ)*(readout b (m-b) l:ℝ):=
  MellinOddKKTwist29SpinWedge.physical (earlier old) savedRows savedPieces conversion (higher old) D B W

theorem cut (old:Archive):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b)=loop 13:=
  MellinOddKKTwist29ActualOptical.cut (earlier old) savedRows savedPieces conversion (higher old)

theorem exact_cut (old:Archive):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b)=
      7410111787410938194732932096000000/584803025179:=
  MellinOddKKTwist29ActualOptical.exact_cut (earlier old) savedRows savedPieces conversion (higher old)

theorem detectors (old:Archive) (F:ℚ→ℚ):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b*F (charge 13 b))=
      loop 13*∑b∈range 14,share b*F (charge 13 b):=
  MellinOddKKTwist29ActualOptical.detectors (earlier old) savedRows savedPieces conversion (higher old) F

theorem computed_cut (old:Archive):
    (∑b∈range 14,tree (fun c q=>evaluate (2*c+3) q 0) 13 b)=loop 13:=
  MellinOddKKTwist29ActualOptical.computed_cut (earlier old) savedRows savedPieces conversion (higher old)

theorem spinning_tree (old:Archive) {m l:ℕ} (D:m+l≤13)
    {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A) (F:ℕ→ℝ→ℝ):
    MellinOddKKTwist29SpinningEinsteinCut.observation m l A F=
      ∑b∈range (m+1),(MellinOddKKTwist29SpinningEinsteinCut.row m l b:ℝ)*F (2*l) (charge m b:ℝ):=
  MellinOddKKTwist29SpinningEinsteinCut.physical
    (earlier old) savedRows savedPieces conversion (higher old) D W F

/-- The old absolute Gamma-dictionary theorem supplies the scalar
calibration with no new arbitrary G factor. This named reattachment
therefore uses the full original published generalized-free norm at
spin 2*l, not a fitted denominator. -/
theorem absolute_gamma (old:Archive) {m l:ℕ} (D:m+l≤13)
    {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A) (F:ℕ→ℝ→ℝ):
    (∑b∈range (m+1),2*(A b (m-b) l)^2/
      (MellinOddKKSpinningGammaDictionary.fixed
        (MellinOddKKSpinningGammaDictionary.odd b)
        (MellinOddKKSpinningGammaDictionary.odd m)*
        MellinOddKKSpinningFreeNorm.observed m b (2*l))*
      F (2*l) (charge m b:ℝ))=
    ∑b∈range (m+1),(MellinOddKKTwist29SpinningEinsteinCut.row m l b:ℝ)*F (2*l) (charge m b:ℝ):=by
  apply MellinOddKKTwist29SpinningEinsteinCut.gamma_observation
    (earlier old) savedRows savedPieces conversion (higher old) D W
  intro b B
  rw [MellinOddKKSpinningGammaDictionary.full B 0,MellinOddKKSpinningFreeNorm.scalar]

#print axioms source
#print axioms cut
#print axioms spinning_tree
#print axioms absolute_gamma
end
end AdS4CFT3.MellinOddKKTwist29NamedArchiveCut
