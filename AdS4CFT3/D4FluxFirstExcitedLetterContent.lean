import AdS4CFT3.D4FluxInterstackFirstLevelBarrier
import AdS4CFT3.D4FluxSignedIndexGroundWitness

/-! # Exact eligible letters one order above the finite-rank magnetic ground

At relative exponent one every tile still preserves its magnetic
value, including all ghost/vector terms. The small residual budget
then forbids every derivative, forbids a neutral fermion, and fixes
the orientation of a possible fermion on a nonzero flux.
A wrongly oriented boson and a fermion each exhaust the full
budget; a neutral scalar uses half of it. These are restrictions
on actual local index letters before cancellation of signed traces. -/
namespace AdS4CFT3.D4FluxFirstExcitedLetterContent
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
open D4FluxFiniteRankIndexDispersion
open D4FluxInterstackFirstLevelBarrier
open D4FluxSignedIndexGroundWitness (direction)
inductive Kind
  | ordinary | neutralForward | neutralReverse | wrong | fermion
  deriving DecidableEq,BEq
def kind {N:ℕ} (m:Flux N):Mode N→Kind
  | .vector ..=>.ordinary
  | .matter i _ r f _ _=>if m i=0 then (if r then .neutralReverse else .neutralForward)
    else if f then .fermion else if r=direction (m i) then .ordinary else .wrong
def cost:Kind→ℤ
  | .ordinary=>0
  | .neutralForward|.neutralReverse=>2
  | .wrong|.fermion=>4
def admissible {N:ℕ} (m:Flux N):Mode N→Prop
  | .vector ..=>True
  | .matter i j r f s _=>s=0 ∧ (f=true→m i≠0 ∧ r=direction (m i))
theorem band {N:ℕ} {m:Flux N} {x:Mode N} (eq:m (endpoints x).1=m (endpoints x).2) (h:loss m x≤4):
    admissible m x ∧ loss m x=cost (kind m x) := by
  cases x with
  | vector b i j=>
    change m i=m j at eq;simp [admissible,loss,degree,score,vectorDegree,vectorScore,kind,cost,eq]
  | matter i j r f s v=>
    change m i=m j at eq
    rcases lt_trichotomy (m i) 0 with z|z|z
    · cases r <;>cases f <;>
        simp [admissible,loss,degree,score,matterDegree,matterScore,orientation,kind,cost,←eq,sign,direction,
          z,not_lt_of_gt z,ne_of_lt z] at h ⊢ <;>omega
    · cases r <;>cases f <;>
        simp [admissible,loss,degree,score,matterDegree,matterScore,orientation,kind,cost,←eq,sign,direction,z] at h ⊢ <;>omega
    · cases r <;>cases f <;>
        simp [admissible,loss,degree,score,matterDegree,matterScore,orientation,kind,cost,←eq,sign,direction,
          z,not_lt_of_gt z,ne_of_gt z] at h ⊢ <;>omega
theorem local_le_total {N:ℕ} {m:Flux N} {xs:List (Mode N)} {x:Mode N} (h:x∈xs):loss m x≤excess m xs := by
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨x,h,rfl⟩)
  intro y hy;obtain ⟨u,_,rfl⟩:=List.mem_map.mp hy;exact nonnegative m u
theorem all_letters {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (low:excess m xs≤4):
    ∀x∈xs,admissible m x ∧ loss m x=cost (kind m x) := by
  have L:=low;rw [excess_eq H] at L
  intro x hx
  apply band (first_level_stays_in_blocks H (by omega) x hx)
  exact (local_le_total hx).trans low
def count {N:ℕ} (m:Flux N) (xs:List (Mode N)) (a:Kind):ℕ:=(xs.filter fun x=>decide (kind m x=a)).length
theorem census {N:ℕ} (m:Flux N) (xs:List (Mode N)):
    (xs.map fun x=>cost (kind m x)).sum=2*((count m xs .neutralForward:ℤ)+count m xs .neutralReverse)+
      4*((count m xs .fermion:ℤ)+count m xs .wrong) := by
  induction xs with
  | nil=>simp [count]
  | cons x xs ih=>cases e:kind m x <;>simp [count,List.filter_cons,e,cost] at ih ⊢ <;>omega
theorem budget {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (low:excess m xs≤4):
    excess m xs=2*((count m xs .neutralForward:ℤ)+count m xs .neutralReverse)+
      4*((count m xs .fermion:ℤ)+count m xs .wrong) := by
  have e:xs.map (loss m)=xs.map (fun x=>cost (kind m x)):=by
    apply List.map_congr_left;intro x hx;exact (all_letters H low x hx).2
  rw [excess,e,census]
end AdS4CFT3.D4FluxFirstExcitedLetterContent
#print axioms AdS4CFT3.D4FluxFirstExcitedLetterContent.budget
