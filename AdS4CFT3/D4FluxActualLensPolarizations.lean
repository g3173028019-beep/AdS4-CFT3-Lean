import AdS4CFT3.D4FluxScalarHarmonicAxialCharacter
import AdS4CFT3.D4FluxKKChargeWeightedTrace

/-! # Complete spin-weighted count using actual ABJM transverse harmonics

This last step removes the unspecialized Weyl-polynomial input from the
scalar part of the lens formula. Its entries are dimensions of spaces
of genuine traceless polynomials on C⁴. In the invariant sector they
are exactly the linearly independent polynomial functions on S⁷/ℤₖ
constructed in the project, not dimensions assigned to names of irreps.
A single finite sum computes every propagating on-shell polarization of
either statistics at each harmonic level for the canonical spin structure. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLensPolarizations
open D4FluxFullKKChargeConvolution (harmonic states scalar)
open D4FluxKKChargeWeightedTrace (scalarSector actualTrace onLens)
open D4FluxScalarHarmonicAxialCharacter (biform mode series)
open D4FluxAllSpinOrbifoldTrace (retained)
def harmonics (k n:ℕ) (m:ℤ):ℚ:=∑a:Fin (n+1),if (k:ℤ)∣2*(a:ℤ)-n-m
  then (Module.finrank ℂ (ABJM.harmonicBiforms a.val (n-a.val)):ℚ) else 0
theorem lens_sector (k n:ℕ) (m:ℤ):scalarSector k n m=harmonics k n m := by
  unfold scalarSector harmonic
  change retained k (D4FluxSpinEightAxialWeyl.character (mode n)) ((n:ℤ)+m)=_
  rw [←D4FluxScalarHarmonicAxialCharacter.physical_character,series,D4FluxKKChargeWeightedTrace.finite,←Fin.sum_univ_eq_sum_range]
  unfold harmonics
  apply Finset.sum_congr rfl;intro a _
  rw [D4FluxMasslessSupergravityOrbifold.atom,Nat.cast_mul,Nat.cast_ofNat,
    D4FluxScalarHarmonicAxialCharacter.actual_biform]
  have A:a.val≤n:=by omega
  have B:(a.val:ℚ)+(n-a.val:ℕ)=n:=by rw [Nat.cast_sub A];ring
  rw [B,show 2*(a.val:ℤ)-((n:ℤ)+m)=2*(a.val:ℤ)-n-m by ring]
theorem physical_scalar (k n:ℕ) [NeZero k]:
    harmonics k n 0=(Module.finrank ℂ (LinearMap.range (ABJM.totalLensRestriction k n)):ℚ) := by
  rw [ABJM.full_lens_polynomial_count,harmonics,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro i _
  have A:i.val≤n:=by omega
  have E:2*(i.val:ℤ)-n-0=(i.val:ℤ)-((n-i.val:ℕ):ℤ):=by rw [Nat.cast_sub A];ring
  rw [E];split_ifs <;>simp [ABJM.harmonic_bidegree_dimension]
theorem all_modes (k n:ℕ) (f:Bool):onLens k n f=
    32*(harmonics k n (-2)+2*harmonics k n 0+harmonics k n 2) := by
  rw [D4FluxKKChargeWeightedTrace.quotient,lens_sector,lens_sector,lens_sector]
theorem sphere_and_antipode (k n:ℕ) [NeZero k] (K:k∣2) (f:Bool):onLens k n f=
    128*(Module.finrank ℂ (LinearMap.range (ABJM.totalLensRestriction k n)):ℚ) := by
  rw [D4FluxKKChargeWeightedTrace.enhancement k n K,lens_sector,physical_scalar]
theorem measured (k n:ℕ) [NeZero k] (f:Bool):actualTrace k n f=
    ((32*(harmonics k n (-2)+2*harmonics k n 0+harmonics k n 2):ℚ):ℂ) := by
  rw [D4FluxKKChargeWeightedTrace.compact_trace,all_modes]
theorem nonnegative (k n:ℕ) (m:ℤ):0≤harmonics k n m := by
  unfold harmonics;apply Finset.sum_nonneg;intro i _;split_ifs <;>positivity
theorem quotient_nonnegative (k n:ℕ) (f:Bool):0≤onLens k n f:=by rw [all_modes];positivity [nonnegative]
end AdS4CFT3.D4FluxActualLensPolarizations
#print axioms AdS4CFT3.D4FluxActualLensPolarizations.measured
#print axioms AdS4CFT3.D4FluxActualLensPolarizations.sphere_and_antipode
