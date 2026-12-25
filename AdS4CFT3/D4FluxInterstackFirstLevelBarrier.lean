import AdS4CFT3.D4FluxFiniteRankIndexDispersion

/-! # Flux-changing roots and bifundamentals first enter two full levels above ground

Energy alone does not exclude a single root bridging neighboring
flux values: its signed calibration cost can be only 3/4. Gauss law
supplies a second, independent obstruction. In each magnetic block
the difference of the left and right center demands vanishes. A
single edge crossing blocks has nonzero boundary in that test, so
any balanced configuration with a crossing has at least two. Using
integral level spacing, its relative exponent is at least two.
This is support before possible signed-index cancellations. -/
namespace AdS4CFT3.D4FluxInterstackFirstLevelBarrier
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
open D4FluxFiniteRankIndexDispersion
def select (v a:ℤ):ℤ:=if a=v then 1 else 0
def dir {N:ℕ}:Mode N→ℤ
  | .matter _ _ r _ _ _=>orientation r
  | .vector node _ _=>if node then -1 else 1
def boundary {N:ℕ} (m:Flux N) (v:ℤ) (x:Mode N):ℤ:=
  dir x*(select v (m (endpoints x).1)-select v (m (endpoints x).2))
def slice {N:ℕ} (m:Flux N) (v:ℤ) (q:Bool→Fin N→ℤ):ℤ:=
  (∑i,select v (m i)*q false i)-(∑i,select v (m i)*q true i)
theorem tested {N:ℕ} (m:Flux N) (v:ℤ) (x:Mode N):slice m v (charge x)=boundary m v x := by
  cases x with
  | matter i j r f s b=>
    simp [slice,charge,boundary,dir,endpoints,mul_left_comm,←Finset.mul_sum,test_unit,mul_sub]
  | vector b i j=>
    cases b <;>simp [slice,charge,boundary,dir,endpoints,mul_sub,Finset.sum_sub_distrib,test_unit] <;>ring
theorem folded {N:ℕ} (m:Flux N) (v:ℤ) (xs:List (Mode N)):
    (xs.map (boundary m v)).sum=slice m v (total xs) := by
  induction xs with
  | nil=>simp [slice,total]
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,ih,←tested m v x]
    unfold slice total;simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib];ring
theorem vanishes {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (v:ℤ):
    (xs.map (boundary m v)).sum=0 := by
  rw [folded,slice]
  have eq (b:Bool) (i:Fin N):total xs b i=k*m i:=H b i
  simp only [eq,sub_self]
theorem closed_edge {N:ℕ} (m:Flux N) (v:ℤ) (x:Mode N) (h:cross m x=false):boundary m v x=0 := by
  have e:m (endpoints x).1=m (endpoints x).2:=by
    by_contra ne;have h':cross m x=true:=decide_eq_true ne;rw [h] at h';cases h'
  simp [boundary,e]
theorem open_edge {N:ℕ} (m:Flux N) (x:Mode N) (h:cross m x=true):
    boundary m (m (endpoints x).1) x≠0 := by
  have ne:m (endpoints x).1≠m (endpoints x).2:=of_decide_eq_true h
  have d:dir x≠0:=by cases x with
    | matter i j r f s b=>cases r <;>simp [dir,orientation]
    | vector b i j=>cases b <;>simp [dir]
  simpa [boundary,select,Ne.symm ne] using d
theorem select_crossings {N:ℕ} (m:Flux N) (v:ℤ) (xs:List (Mode N)):
    ((xs.filter (cross m)).map (boundary m v)).sum=(xs.map (boundary m v)).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases e:cross m x <;>simp [List.filter_cons,e,ih,closed_edge m v x]
theorem no_isolated_edge {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs):
    (xs.filter (cross m)).length≠1 := by
  intro h;obtain ⟨x,e⟩:=List.length_eq_one_iff.mp h
  have hx:x∈xs.filter (cross m):=by rw [e];simp
  have ne:=open_edge m x (List.mem_filter.mp hx).2
  have q:=(select_crossings m (m (endpoints x).1) xs).trans (vanishes H _)
  rw [e] at q;exact ne (by simpa using q)
theorem barrier {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs)
    (crossed:∃x∈xs,cross m x=true):8≤excess m xs := by
  obtain ⟨x,h,q⟩:=crossed
  have hx:x∈xs.filter (cross m):=List.mem_filter.mpr ⟨h,q⟩
  have pos:0<(xs.filter (cross m)).length:=List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  have one:=no_isolated_edge H;have bound:=cost_of_crossings m xs;have d:=spacing H;omega
theorem first_level_stays_in_blocks {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs)
    (low:indexDegree4 m xs≤2*k*(∑i,|m i|)+4):∀x∈xs,m (endpoints x).1=m (endpoints x).2 := by
  intro x h;by_contra ne
  have t:=barrier H ⟨x,h,decide_eq_true ne⟩;rw [excess_eq H] at t;omega
end AdS4CFT3.D4FluxInterstackFirstLevelBarrier
#print axioms AdS4CFT3.D4FluxInterstackFirstLevelBarrier.first_level_stays_in_blocks
