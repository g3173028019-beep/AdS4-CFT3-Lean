import AdS4CFT3.MellinOddKKThirdLowShellGroups
/-! Exact grouped contribution of physical top deficit 4. -/
namespace AdS4CFT3.MellinOddKKThirdLowShellGroup4
open Finset
open MellinOddKKThirdLowShellGroups (group closed)
open MellinOddKKFourTiltRelativeSmall
open MellinOddKKFourTiltRelativeProducts
open MellinOddKKReciprocalVandermondeShift (ratio)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

set_option maxHeartbeats 5000000 in
theorem exact (c l:ℚ) (D:ℕ) (H:2≤D) (hc:(D:ℚ)+1/2<c) (hl:0≤l):
    group c l D 4=closed c l D 4:=by
  have D1:1≤D:=by omega
  have hd:(2:ℚ)≤D:=by exact_mod_cast H
  unfold group closed
  norm_num [sum_range_succ,relative,evenRel,oddRel,E0,E2,E4,O1,O3,oddPref,ladder,R,ratio,poch,Nat.cast_sub D1,Nat.cast_sub H]
  field_simp (disch := first | positivity | linarith | omega)
  <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdLowShellGroup4
