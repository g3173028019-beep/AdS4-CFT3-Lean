import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-! # Keep existing original Ward receipts when a sharper degree needs a shorter mesh
In particular a final verified four-charge segment is not evaluated
again just because only its first one, two or three charges are now
necessary in the polynomial identity theorem. -/
namespace AdS4CFT3.MellinOddKKSixthShortMesh
open MellinOddKKCertifiedRowPrefix (interval)
theorem restrict {g:ℚ→ℕ→ℕ→ℚ} {q l s a b:ℕ} (h:a≤b) (H:interval g q l s b):
    interval g q l s a:=fun i=>H ⟨i.val,i.isLt.trans_le h⟩
end AdS4CFT3.MellinOddKKSixthShortMesh
