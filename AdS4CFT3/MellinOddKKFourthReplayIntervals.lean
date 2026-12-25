import AdS4CFT3.MellinOddKKFourthTriangle
/-!
# Bounded-memory exact replay of disjoint charge intervals

A degree-d identity requires d+1 distinct certified values. Splitting
the set of witnesses before reduction prevents any dependence of the
kernel's peak memory on the total number of samples. Concatenation is
proved within Lean; it cannot skip or double-count an evaluation.
-/
namespace AdS4CFT3.MellinOddKKFourthReplayIntervals
open MellinOddKKFourthTriangle (table)
open MellinOddKKHigherRowCertificate (Replays trial)

def point (q l k:ℕ):Prop:=trial (table ((k:ℕ)+2)) (k+2) q l=table ((k:ℕ)+2) q l
instance (q l k:ℕ):Decidable (point q l k):=inferInstanceAs (Decidable (_=_))
def band (q l start count:ℕ):Prop:=∀i:Fin count,point q l (start+i)
instance (q l s n:ℕ):Decidable (band q l s n):=inferInstanceAs (Decidable (∀_i:Fin n,_))

theorem append {q l start a b:ℕ} (lo:band q l start a) (hi:band q l (start+a) b):
    band q l start (a+b) := by
  intro j
  by_cases h:j.val<a
  · exact lo ⟨j.val,h⟩
  · have t:j.val-a<b:=by have:=j.isLt;omega
    have H:=hi ⟨j.val-a,t⟩
    have eq:start+a+(j.val-a)=start+j.val:=by omega
    exact eq ▸ H

theorem complete {q l n:ℕ} (H:band q l 0 n):Replays table q l n := by
  intro i
  have h:=H i
  change point q l (0+i.val) at h
  rw [zero_add] at h
  unfold point at h
  exact h
end AdS4CFT3.MellinOddKKFourthReplayIntervals
