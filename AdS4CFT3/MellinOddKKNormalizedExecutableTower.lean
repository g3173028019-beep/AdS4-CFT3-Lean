import AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
/-!
# Completely spin-factored exact physical primary tower

Closed normalized q=0,1,2 data initialize the genuine decreasing
radial recursion. Every further ancestor uses only relative
spin/radial factors and the original physical normalized
projector. The actual absolute CFT primary is recovered once,
at the final output, from its original Ward head and leading
collinear weight. No candidate grid or numerical fit enters.
-/
namespace AdS4CFT3.MellinOddKKNormalizedExecutableTower
open Finset
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (reduced)
open MellinOddKKRelativeSpinSource (radial spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKNormalizedPhysicalRecurrence (normalized)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
noncomputable section

def initial (A:ℚ) (q J:ℕ):ℚ:=
  if q=0 then 1 else if q=1 then angularDifference A J else simplified A J

theorem initial_exact (p q l:ℕ) (hp:1<(p:ℚ)) (hq:q≤2):
    initial (a₀ p) q (2*l)=normalized p q l:=by
  rcases (show q=0∨q=1∨q=2 by omega) with rfl|rfl|rfl
  · unfold initial;rw [if_pos rfl,MellinOddKKNormalizedPhysicalRecurrence.zero p l hp]
  · unfold initial;rw [if_neg (by decide),if_pos rfl,MellinOddKKNormalizedPhysicalRecurrence.one p l hp]
  · unfold initial;rw [if_neg (by decide),if_neg (by decide),MellinOddKKNormalizedPhysicalRecurrence.two p l hp]

def evaluate (p q l:ℕ):ℚ:=
  if q≤2 then initial (a₀ p) q (2*l) else
    radial (a₀ p) (2*l) q*reduced p q l-
      ∑i:Fin q,∑k∈range (q-i.val+1),
        spin (a₀ p) (2*l) k*evaluate p i.val (l+k)*relative p i.val (l+k) (q-i.val) l
termination_by q
decreasing_by exact i.isLt

theorem normalized_exact (p:ℕ) (hp:1<(p:ℚ)) (q l:ℕ):
    evaluate p q l=normalized p q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q ih=>
    rw [evaluate]
    split_ifs with H
    · exact initial_exact p q l hp H
    · rw [MellinOddKKNormalizedPhysicalRecurrence.actual p q l hp]
      congr 1
      rw [←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl;intro i hi
      apply sum_congr rfl;intro k hk
      rw [ih i.val i.isLt (l+k)]

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=weight (a₀ p) (2*l)*evaluate p q l/head₀ p q (2*l):=by
  rw [normalized_exact p hp q l]
  unfold normalized
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  have H:head₀ p q (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne'
  field_simp [W,H]

#print axioms actual
end
end AdS4CFT3.MellinOddKKNormalizedExecutableTower
