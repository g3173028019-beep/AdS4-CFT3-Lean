import AdS4CFT3.MellinOddKKTwist29ActualOptical
import AdS4CFT3.MellinOddKKFiniteTwistWardUnits
/-!
# Original spinning Einstein coefficients through the twist-29 wedge

The same physical primary triangles used in the scalar mixed cut also
carry even spins J=2l at every incidence m+l≤13. No zero-filled table
corners are used. This is an extension of the finite degree-seven
spinning wedge, with the precise archived source/conversion inputs
still explicit and the real Ward equations required in their original
signed units.
-/
namespace AdS4CFT3.MellinOddKKTwist29SpinWedge
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFiniteTwistCutFrame (gravity charge)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces)
open MellinOddKKTwist29Charge15Spectrum (Higher)
open MellinOddKKTwist29NormalizedP3ArchivedConversionBridge (SavedConversion)
open MellinOddKKTwist29Measure (readout)
open MellinOddKKFiniteTwistWardUnits (Inputs)
noncomputable section

theorem source (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l b:ℕ}
    (depth:m+l≤13) (B:b≤m):
    spectrum (oddCharge b) (m-b) l=readout b (m-b) l:=by
  unfold readout
  by_cases E0:b=0
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge3Spectrum.physical old saved pieces C _ _ (by omega)
  by_cases E1:b=1
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge5Spectrum.physical old saved pieces _ _ (by omega)
  by_cases E2:b=2
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge7Spectrum.physical old saved _ _ (by omega)
  by_cases E3:b=3
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge9Spectrum.physical old saved _ _ (by omega)
  by_cases E4:b=4
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge11Spectrum.physical old saved _ _ (by omega)
  by_cases E5:b=5
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge13Spectrum.physical old saved _ _ (by omega)
  by_cases E6:b=6
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge15Spectrum.physical high _ _ (by omega)
  rw [ite_eq_right E0,ite_eq_right E1,ite_eq_right E2,ite_eq_right E3,
    ite_eq_right E4,ite_eq_right E5,ite_eq_right E6]
  exact high b (by omega) (by omega) _ _ (by omega)

/-- The Ward input covers the triangular domain, not an arbitrary
claim about the numerical OPE values. The original all-order
nonzero-head argument recovers the true signed coefficients first. -/
theorem physical (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l b:ℕ}
    (depth:m+l≤13) (B:b≤m) {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A):
    A b (m-b) l=(gravity b:ℝ)*(readout b (m-b) l:ℝ):=by
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [MellinOddKKFiniteTwistWardUnits.finite hp (W b (by omega)) (m-b) l (by omega),
    source old saved pieces C high depth B]

/-- Arbitrary physical charge and spin detectors; their values need
not be polynomial. Spin is the physical 2*l throughout. -/
theorem detector (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l:ℕ}
    (depth:m+l≤13) {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A) (F:ℕ→ℝ→ℝ):
    (∑b∈range (m+1),A b (m-b) l*F (2*l) (charge m b:ℝ))=
    ∑b∈range (m+1),(gravity b*readout b (m-b) l:ℚ)*F (2*l) (charge m b:ℝ):=by
  apply sum_congr rfl
  intro b hb
  have B:b≤m:=by have:=mem_range.mp hb;omega
  rw [physical old saved pieces C high depth B W,Rat.cast_mul]

/-- At spin zero on the outermost shell, the original and the scalar
optical source agree, with no new independent measurement claimed. -/
theorem scalar_edge (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {b:ℕ} (B:b≤13):
    spectrum (oddCharge b) (13-b) 0=MellinOddKKTwist29Measure.scalar b (13-b):=
  source old saved pieces C high (m:=13) (l:=0) (by omega) B

#print axioms source
#print axioms physical
#print axioms detector
end
end AdS4CFT3.MellinOddKKTwist29SpinWedge
