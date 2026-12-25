import AdS4CFT3.MellinOddKKNormalizedTrialRows
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
/-!
# Normalized candidate certificates imply the existing absolute trial equation

An existing finite candidate grid can be normalized algebraically
without rechecking any old Ward node. A successful exact normalized
new residual then implies its original absolute trial equality,
so all historical and newly checked diagonal proof interfaces
remain usable. No assertion that arbitrary candidates are physical
is made by this change of normalization.
-/
namespace AdS4CFT3.MellinOddKKNormalizedCandidateBridge
open Finset
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKRelativeSpinSource (radial spin weight_spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKRayTriangle (addTerms_range)
noncomputable section

def normalizeCandidate (g:ℕ→ℕ→ℚ) (p i l:ℕ):ℚ:=
  g i l*head₀ p i (2*l)/weight (a₀ p) (2*l)

theorem ancestor (g:ℕ→ℕ→ℚ) (p q l i k:ℕ) (hp:1<(p:ℚ)):
    g i (l+k)*MellinOddKKPrunedShellPhysicalTrial.computed p i (l+k) (q-i) l/
      weight (a₀ p) (2*l)=
      spin (a₀ p) (2*l) k*normalizeCandidate g p i (l+k)*relative p i (l+k) (q-i) l:=by
  let A:=a₀ (p:ℚ);let J:=2*l;let M:=2*(l+k)
  have A0:0<A:=by unfold A a₀;linarith
  have W:weight A J≠0:=(weight_pos A0 J).ne'
  have U:weight A M≠0:=(weight_pos A0 M).ne'
  have H:weight A M=weight A J*spin A J k:=by
    rw [show M=J+2*k by unfold M J;omega,weight_spin A0]
  rw [MellinOddKKPrunedShellPhysicalTrial.exact _ _ _ _ _ hp,
    ←MellinOddKKRelativePhysicalTransfer.factored _ _ _ _ _ hp]
  unfold normalizeCandidate
  change g i (l+k)*(head₀ p i M*relative p i (l+k) (q-i) l)/weight A J=
    spin A J k*(g i (l+k)*head₀ p i M/weight A M)*relative p i (l+k) (q-i) l
  field_simp [W,U]
  rw [H];ring

theorem scaled (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKClosedTrialRows.trial g p q l*head₀ p q (2*l)/weight (a₀ p) (2*l)=
      MellinOddKKNormalizedTrialRows.trial (normalizeCandidate g p) p q l:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same g p q l hp]
  unfold MellinOddKKPrunedShellPhysicalTrial.trial MellinOddKKNormalizedTrialRows.trial
  have H:head₀ p q (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne'
  rw [div_mul_cancel₀ _ H,sub_div,MellinOddKKDepthNormalizedTrial.source_exact p q l hp,
    MellinOddKKFastClosedTower.source_exact,MellinOddKKNormalizedPhysicalRecurrence.source_exact p q l hp,
    MellinOddKKNormalizedTrialRows.source_exact]
  congr 1
  unfold MellinOddKKPrunedShellPhysicalTrial.band MellinOddKKPrunedShellPhysicalTrial.strip
    MellinOddKKNormalizedTrialRows.band MellinOddKKNormalizedTrialRows.strip
  simp only [addTerms_range,Nat.zero_add,Nat.add_zero,Finset.sum_div]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro k hk
  exact ancestor g p q l i k hp

theorem absolute (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ))
    (H:MellinOddKKNormalizedTrialRows.trial (normalizeCandidate g p) p q l=normalizeCandidate g p q l):
    MellinOddKKClosedTrialRows.trial g p q l=g q l:=by
  rw [←scaled g p q l hp] at H
  unfold normalizeCandidate at H
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  have P:head₀ p q (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne'
  exact (mul_left_inj' P).mp ((div_left_inj' W).mp H)

#print axioms scaled
#print axioms absolute
end
end AdS4CFT3.MellinOddKKNormalizedCandidateBridge
