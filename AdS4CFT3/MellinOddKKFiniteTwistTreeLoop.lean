import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
import AdS4CFT3.MellinOddKKSeventhInwardCharge3
import AdS4CFT3.MellinOddKKSixthFullCharge5
import AdS4CFT3.MellinOddKKSixthAnchorRecovery
/-!
# Exhaustive, charge-resolved odd Einstein × R⁴ cut through twist seventeen

For τ=2m+3, every allowed channel has p=2b+3 and radial order m-b.
The inward end of τ=17 requires the seventh scalar at p=3 and the
sixth scalar at p=5; both come from four-leg Ward projections, not
from the independently inverted one-loop Mellin amplitude. All other
entries were already in the lower source triangle. The result is the
whole *finite* charge measure at these twists, not a continuum angular
distribution or a solution of contact ambiguities.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistTreeLoop
open Finset
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSixthFiniteSource (Archive)
def primary (b q:ℕ):ℚ:=spectrum (oddCharge b) q 0
def known (b q:ℕ):ℚ:=if q=7 then 12608026259/356745675 else table (oddCharge b) q 0
def data (m b:ℕ):ℚ:=tree known m b/loop m
def observe (m:ℕ) (F:ℚ→ℚ):ℚ:=∑b∈range (m+1),tree primary m b*F (charge m b)
def Inputs (m:ℕ):Prop:=∀b,b≤m→ Archive (oddCharge b)

theorem attached {m:ℕ} (small:m≤7) (old:Inputs m) {b:ℕ} (allowed:b≤m):
    primary b (m-b)=known b (m-b):=by
  unfold primary known
  by_cases low:m-b≤5
  · rw [if_neg (by omega),MellinOddKKSixthTriangle.lower _ _ _ (by omega)]
    exact (old b allowed).lower (m-b) 0 (by omega)
  · by_cases seven:m-b=7
    · have hb:b=0:=by omega
      subst b
      rw [if_pos seven,seven]
      have zp:oddCharge 0=3:=by norm_num [oddCharge]
      have earlier:=old 0 (by omega);rw [zp] at earlier ⊢
      exact MellinOddKKSeventhInwardCharge3.scalar_weight (MellinOddKKSixthAnchorRecovery.small earlier)
    · have six:m-b=6:=by omega
      rw [if_neg seven,six]
      have h:b=0 ∨ b=1:=by omega
      rcases h with rfl|rfl
      · have zp:oddCharge 0=3:=by norm_num [oddCharge]
        have earlier:=old 0 allowed;rw [zp] at earlier ⊢
        exact MellinOddKKSixthAnchorRecovery.small earlier _ _ (by decide)
      · have zp:oddCharge 1=5:=by norm_num [oddCharge]
        have earlier:=old 1 allowed;rw [zp] at earlier ⊢
        exact MellinOddKKSixthFullCharge5.actual earlier _ _ (by decide)

theorem resolved {m:ℕ} (small:m≤7) (old:Inputs m) {b:ℕ} (allowed:b≤m):
    tree primary m b=tree known m b:=by unfold tree;rw [attached small old allowed]
theorem entries:∀m:Fin 8,∀b:Fin (m.val+1),0<data m.val b.val:=by decide +kernel
theorem mass:∀m:Fin 8,(∑b∈range (m.val+1),tree known m.val b)=loop m.val:=by decide +kernel
theorem moments:
    (∑b∈range 8,data 7 b*charge 7 b)=1091531268096361/1246075910356992 ∧
    data 7 0=37824078777/207679318392832 ∧ data 7 7=6997703625/17985175552:=by decide +kernel

theorem independent {m:ℕ} (small:m≤7) (old:Inputs m):observe m (fun _=>1)=loop m:=by
  unfold observe;simp only [mul_one]
  rw [sum_congr rfl (fun b hb=>resolved small old (by have:=mem_range.mp hb;omega))]
  exact mass ⟨m,by omega⟩
theorem all_detectors {m:ℕ} (small:m≤7) (old:Inputs m) (F:ℚ→ℚ):
    observe m F=loop m*∑b∈range (m+1),data m b*F (charge m b):=by
  have nz:(loop m)≠0:=(MellinOddKKFiniteTwistCutFrame.positive_through_seven ⟨m,by omega⟩).ne'
  unfold observe;rw [mul_sum]
  apply sum_congr rfl;intro b hb
  rw [resolved small old (by have:=mem_range.mp hb;omega)]
  unfold data;field_simp
theorem first_moment (old:Inputs 7):
    observe 7 id/loop 7=1091531268096361/1246075910356992:=by
  rw [all_detectors (by decide) old]
  have nz:(loop 7)≠0:=(MellinOddKKFiniteTwistCutFrame.positive_through_seven ⟨7,by decide⟩).ne'
  rw [mul_div_cancel_left₀ _ nz];exact moments.1
#print axioms independent
#print axioms all_detectors
end AdS4CFT3.MellinOddKKFiniteTwistTreeLoop
