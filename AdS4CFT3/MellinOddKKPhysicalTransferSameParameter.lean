import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
import AdS4CFT3.MellinOddKKFiniteWardWindow
/-!
# Physical Ward transfer transport at the same absolute angular parameter

The original pruned absolute physical projection divides off its
charge-dependent Ward head. The entire remaining normalized direct
projection is a function of the absolute angular parameter, depth
and spins. Two physical charge/radial labels with the same A therefore
share every actual normalized wave, including clipped supports.
The old and new absolute heads are never identified with one another.
-/
namespace AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKPrunedShellPhysicalTransfer (direct actual_in_band)
noncomputable section

attribute [local irreducible] transfer direct head₀

theorem actual (p i p' i' j d L:ℕ)
    (hp:1<(p:ℚ)) (hp':1<(p':ℚ)) (h:L≤2*j)
    (A:a₀ (p:ℚ)+i=a₀ (p':ℚ)+i') (v:ℚ)
    (T:transfer p' i' (2*j) d L=head₀ p' i' (2*j)*v):
    transfer p i (2*j) d L=head₀ p i (2*j)*v:=by
  have D:=actual_in_band p i j d L hp h
  have D':=actual_in_band p' i' j d L hp' h
  have H:head₀ p' i' (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp' i' (2*j)).ne'
  have E:=congrArg (fun a:ℚ=>direct a (2*j) d L) A
  have Y:=mul_left_cancel₀ H (D'.symm.trans T)
  exact D.trans (congrArg (fun w:ℚ=>head₀ p i (2*j)*w) (E.trans Y))

#print axioms actual
end
end AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
