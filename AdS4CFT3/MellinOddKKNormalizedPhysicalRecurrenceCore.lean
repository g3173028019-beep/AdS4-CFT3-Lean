import AdS4CFT3.MellinOddKKRelativeSpinSource
import AdS4CFT3.MellinOddKKRelativePhysicalTransfer
import AdS4CFT3.MellinOddKKSpinFactoredSource
/-!
# Original all-depth normalized physical recurrence, dependency-minimal core

The original API namespace, unique normalized definition and all-order
entry, source and recurrence theorems are moved verbatim from
MellinOddKKNormalizedPhysicalRecurrence. This avoids an unrelated
second-depth closed-polynomial proof dependency for new original
numerical residuals. The old module imports this core and retains the
already existing low-depth specialization proofs.
-/
namespace AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
open Finset
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (reduced)
open MellinOddKKRelativeSpinSource (radial spin weight_radial weight_spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
noncomputable section

def normalized (p q l:ℕ):ℚ:=
  spectrum p q l*head₀ p q (2*l)/weight (a₀ p) (2*l)

theorem entry_exact (p q l i k:ℕ) (hp:1<(p:ℚ)):
    entry p q l i (l+k)/weight (a₀ p) (2*l)=
      spin (a₀ p) (2*l) k*normalized p i (l+k)*relative p i (l+k) (q-i) l:=by
  let A:=a₀ (p:ℚ);let J:=2*l;let M:=2*(l+k)
  have A0:0<A:=by unfold A a₀;linarith
  have W:weight A J≠0:=(weight_pos A0 J).ne'
  have U:weight A M≠0:=(weight_pos A0 M).ne'
  have H:weight A M=weight A J*spin A J k:=by
    rw [show M=J+2*k by unfold M J;omega,weight_spin A0]
  unfold entry normalized
  rw [←MellinOddKKRelativePhysicalTransfer.factored p i (l+k) (q-i) l hp]
  change spectrum p i (l+k)*(head₀ p i M*relative p i (l+k) (q-i) l)/weight A J=
    spin A J k*(spectrum p i (l+k)*head₀ p i M/weight A M)*relative p i (l+k) (q-i) l
  field_simp [W,U]
  rw [H]
  ring

theorem source_exact (p q l:ℕ) (hp:1<(p:ℚ)):
    exactSource p q l/weight (a₀ p) (2*l)=radial (a₀ p) (2*l) q*reduced p q l:=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [MellinOddKKSpinFactoredSource.physical hp,weight_radial A0]
  field_simp [(weight_pos A0 (2*l)).ne'] <;> ring

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)):
    normalized p q l=radial (a₀ p) (2*l) q*reduced p q l-
      ∑i∈range q,∑k∈range (q-i+1),
        spin (a₀ p) (2*l) k*normalized p i (l+k)*relative p i (l+k) (q-i) l:=by
  unfold normalized
  rw [MellinOddKKClosedProjectedRecurrence.physical p q l hp]
  have H:head₀ p q (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne'
  rw [div_mul_cancel₀ _ H,sub_div,source_exact p q l hp,Finset.sum_div]
  congr 1
  apply sum_congr rfl;intro i hi
  rw [Finset.sum_div]
  apply sum_congr rfl;intro k hk
  rw [entry_exact p q l i k hp]
  rfl

#print axioms actual
end
end AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
