import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R0
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R1
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K1R0
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K1R1
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R0
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R1
import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R2
import AdS4CFT3.MellinOddKKThirdRadialIntermediateActual
/-!
# Actual third-depth intermediate waves at clipped spins 2 and 4

The three separately evaluated clipped physical readouts use
their original smaller spin caps. Their shell sums agree with
the explicit rational functions of the non-clipped derivation;
this is checked rather than assumed by extrapolation.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedActual
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem clipped2k1 {A:ℚ} (hA:1/2<A):direct A 2 3 0=wave1 A 2:=by
  have A0:0<A:=by linarith
  have H:direct A 2 3 0=(MellinOddKKClippedRadialNormalizer.clipped A 2 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 2 3 0*MellinOddKKGeneralRadialShellRatio.scaleFactor A 2 0*MellinOddKKPrunedShellNormalizedReadout.readout (A+0) 2 3 0) + (MellinOddKKClippedRadialNormalizer.clipped A 2 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 2 3 1*MellinOddKKGeneralRadialShellRatio.scaleFactor A 2 1*MellinOddKKPrunedShellNormalizedReadout.readout (A+1) 0 2 0):=by
    unfold direct
    norm_num only [show (2:ℕ)-0=2 by decide,show (2:ℕ)/2=1 by decide,min_eq_right (by decide:1≤3),
      sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,add_zero]
    ring
  rw [H,MellinOddKKThirdRadialClippedShellJ2K1R0.physical hA,
    MellinOddKKThirdRadialClippedShellJ2K1R1.physical hA]
  unfold MellinOddKKThirdRadialClippedShellJ2K1R0.val MellinOddKKThirdRadialClippedShellJ2K1R1.val wave1
  norm_num
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem clipped4k1 {A:ℚ} (hA:1/2<A):direct A 4 3 2=wave1 A 4:=by
  have A0:0<A:=by linarith
  have H:direct A 4 3 2=(MellinOddKKClippedRadialNormalizer.clipped A 4 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 4 3 0*MellinOddKKGeneralRadialShellRatio.scaleFactor A 4 0*MellinOddKKPrunedShellNormalizedReadout.readout (A+0) 4 3 2) + (MellinOddKKClippedRadialNormalizer.clipped A 4 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 4 3 1*MellinOddKKGeneralRadialShellRatio.scaleFactor A 4 1*MellinOddKKPrunedShellNormalizedReadout.readout (A+1) 2 2 2):=by
    unfold direct
    norm_num only [show (4:ℕ)-2=2 by decide,show (2:ℕ)/2=1 by decide,min_eq_right (by decide:1≤3),
      sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,add_zero]
    ring
  rw [H,MellinOddKKThirdRadialClippedShellJ4K1R0.physical hA,
    MellinOddKKThirdRadialClippedShellJ4K1R1.physical hA]
  unfold MellinOddKKThirdRadialClippedShellJ4K1R0.val MellinOddKKThirdRadialClippedShellJ4K1R1.val wave1
  norm_num
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem clipped4k2 {A:ℚ} (hA:1/2<A):direct A 4 3 0=wave2 A 4:=by
  have A0:0<A:=by linarith
  have H:direct A 4 3 0=(MellinOddKKClippedRadialNormalizer.clipped A 4 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 4 3 0*MellinOddKKGeneralRadialShellRatio.scaleFactor A 4 0*MellinOddKKPrunedShellNormalizedReadout.readout (A+0) 4 3 0) + (MellinOddKKClippedRadialNormalizer.clipped A 4 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 4 3 1*MellinOddKKGeneralRadialShellRatio.scaleFactor A 4 1*MellinOddKKPrunedShellNormalizedReadout.readout (A+1) 2 2 0) + (MellinOddKKClippedRadialNormalizer.clipped A 4 3*MellinOddKKGeneralRadialShellRatio.radialFactor A 4 3 2*MellinOddKKGeneralRadialShellRatio.scaleFactor A 4 2*MellinOddKKPrunedShellNormalizedReadout.readout (A+2) 0 1 0):=by
    unfold direct
    norm_num only [show (4:ℕ)-0=4 by decide,show (4:ℕ)/2=2 by decide,min_eq_right (by decide:2≤3),
      sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,add_zero]
    ring
  rw [H,MellinOddKKThirdRadialClippedShellJ4K2R0.physical hA,
    MellinOddKKThirdRadialClippedShellJ4K2R1.physical hA,
    MellinOddKKThirdRadialClippedShellJ4K2R2.physical hA]
  unfold MellinOddKKThirdRadialClippedShellJ4K2R0.val MellinOddKKThirdRadialClippedShellJ4K2R1.val MellinOddKKThirdRadialClippedShellJ4K2R2.val wave2
  norm_num
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual_one (p i u:ℕ) (hp:1<(p:ℚ)) (hu:1≤u):
    transfer p i (2*u) 3 (2*(u-1))=head₀ p i (2*u)*wave1 (a₀ p+i) (2*u:ℕ):=by
  by_cases U:3≤u
  · exact MellinOddKKThirdRadialIntermediateActual.actual_one p i u hp U
  · rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i u 3 _ hp (by omega)]
    have A0:1/2<a₀ (p:ℚ)+i:=by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
    have E:u=1∨u=2:=by omega
    rcases E with rfl|rfl
    · rw [clipped2k1 A0];norm_num
    · rw [clipped4k1 A0];norm_num

theorem actual_two (p i u:ℕ) (hp:1<(p:ℚ)) (hu:2≤u):
    transfer p i (2*u) 3 (2*(u-2))=head₀ p i (2*u)*wave2 (a₀ p+i) (2*u:ℕ):=by
  by_cases U:3≤u
  · exact MellinOddKKThirdRadialIntermediateActual.actual_two p i u hp U
  · have E:u=2:=by omega
    subst u
    rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i 2 3 _ hp (by omega),
      clipped4k2 (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])];norm_num

#print axioms actual_one
#print axioms actual_two
end
end AdS4CFT3.MellinOddKKThirdRadialClippedActual
