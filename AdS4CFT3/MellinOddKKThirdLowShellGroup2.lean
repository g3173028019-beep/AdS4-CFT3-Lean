import AdS4CFT3.MellinOddKKThirdLowShortRatios
import AdS4CFT3.MellinOddKKThirdLowTiltCombination
/-! Exact grouped contribution of physical top deficit 2. -/
namespace AdS4CFT3.MellinOddKKThirdLowShellGroup2
open Finset
open MellinOddKKThirdLowShellGroups (group closed)
open MellinOddKKFourTiltRelativeSmall
open MellinOddKKFourTiltRelativeProducts
open MellinOddKKReciprocalVandermondeShift (ratio)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKThirdLowShortRatios (short transport ladder0 ladder1 ladder2)
noncomputable section
set_option maxRecDepth 2000

set_option maxHeartbeats 5000000 in
theorem exact (c l:ℚ) (D:ℕ) (H:2≤D) (hc:(D:ℚ)+1/2<c) (hl:0≤l):
    group c l D 2=closed c l D 2:=by
  have D1:1≤D:=by omega
  have hd:(2:ℚ)≤D:=by exact_mod_cast H
  rw [MellinOddKKThirdLowTiltCombination.two c l D H hc hl]
  simp only [transport c (c+l) D 0 0 (by omega),transport c (c+l) D 1 0 (by omega),
    transport c (c+l) D 2 0 (by omega),transport c (c+l) D 2 1 D1,
    transport c (c+l) D 3 1 D1,ladder0,ladder1 D D1]
  unfold short closed
  norm_num [poch]
  have A:0<c+l:=by linarith
  have C:0<c:=by linarith
  have B:0<c+l+c-1/2:=by linarith
  field_simp (disch:=first|positivity|linarith) <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdLowShellGroup2
