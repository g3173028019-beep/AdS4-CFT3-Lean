import AdS4CFT3.MellinOddKKBetaShiftedDifference
/-!
# Exact parity selection for the symmetric physical two-beta difference

For a balanced live mark (the amount of Taylor displacement
equals the deficit from its top Newton mark), both beta
parameters coincide. Every odd difference moment then
vanishes by the original finite centered moment theorem.
-/
namespace AdS4CFT3.MellinOddKKBetaDifferenceParity
open Finset
open MellinOddKKCenteredBetaPair (difference center_expansion)
open MellinOddKKCenteredBetaMoments (odd_moment)
open MellinOddKKBetaShiftedDifference (shifted symmetric)
noncomputable section

theorem odd {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u v v (2*d+1)=0:=by
  rw [symmetric,center_expansion]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro k hk
  have K:k≤2*d+1:=by have:=mem_range.mp hk;omega
  by_cases E:k%2=0
  · have H:2*d+1-k=2*(d-k/2)+1:=by omega
    rw [H,odd_moment hv _ (d-k/2) (by omega)]
    ring
  · have H:k=2*(k/2)+1:=by omega
    rw [H,odd_moment hu _ (k/2) (by omega)]
    ring

#print axioms odd
end
end AdS4CFT3.MellinOddKKBetaDifferenceParity
