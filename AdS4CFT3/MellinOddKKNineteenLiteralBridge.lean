import AdS4CFT3.MellinOddKKWardNineteenTables
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# Physical equivalence of the finite array and analytic source bases

The p=5 grid ends on top of the all-p sixth triangle, and p=3 uses
its already measured degree-seven extension. Checking these finite
coefficient arrays involves only printed rational quantities, not a
single replay of a historical descendant equation.
-/
namespace AdS4CFT3.MellinOddKKNineteenLiteralBridge
open MellinOddKKWardNineteenTables
open MellinOddKKNineteenIntegerChargeGrid
open MellinOddKKHigherRowCertificate (trial trial_exact hereditary)

theorem finite5 : ∀ i j:Fin 8, i.val+j.val≤7→
    grid5 i.val j.val=at5 i.val j.val := by decide +kernel

theorem trial5 (q:Fin 8)
    (source : trial at5 5 q.val (7-q.val)=at5 q.val (7-q.val)) :
    trial grid5 5 q.val (7-q.val)=edge5 q.val := by
  have full:q.val+(7-q.val)=7:=by have:=q.isLt;omega
  have same (i j:ℕ) (h:i+j≤7):grid5 i j=at5 i j:=
    finite5 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  have val:=same q.val (7-q.val) (by omega)
  rw [show grid5 q.val (7-q.val)=edge5 q.val by simp [grid5,graft,full]] at val
  rw [val,←source,trial_exact,trial_exact]
  exact hereditary (fun i j h=>same i j (by omega))

theorem finite3 : ∀ i j:Fin 9, i.val+j.val≤8→
    grid3 i.val j.val=at3 i.val j.val := by decide +kernel

theorem trial3 (q:Fin 9)
    (source : trial at3 3 q.val (8-q.val)=at3 q.val (8-q.val)) :
    trial grid3 3 q.val (8-q.val)=edge3 q.val := by
  have full:q.val+(8-q.val)=8:=by have:=q.isLt;omega
  have same (i j:ℕ) (h:i+j≤8):grid3 i j=at3 i j:=
    finite3 ⟨i,by omega⟩ ⟨j,by omega⟩ h
  have val:=same q.val (8-q.val) (by omega)
  rw [show grid3 q.val (8-q.val)=edge3 q.val by simp [grid3,graft,full]] at val
  rw [val,←source,trial_exact,trial_exact]
  exact hereditary (fun i j h=>same i j (by omega))
end AdS4CFT3.MellinOddKKNineteenLiteralBridge
