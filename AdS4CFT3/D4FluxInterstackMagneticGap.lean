import AdS4CFT3.D4FluxInterstackFirstLevelBarrier
import AdS4CFT3.D4FluxSignedIndexGroundWitness

/-! # Dependence of the inter-stack onset on actual GNO gaps

A sign-independent bound separates the first inter-stack degree by
2δ−1, where δ is a positive lower bound on distinct magnetic
eigenvalue separations. When neighbors at the minimal separation
are not of opposite nonzero signs, the integral level bound improves
to 2δ. An explicit oppositely oriented vector-root pair exhibits
the latter degree whenever δ is attained. These are statements
about possible terms in the projected holonomy-charge expansion,
not about a non-cancelling signed index coefficient. -/
namespace AdS4CFT3.D4FluxInterstackMagneticGap
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
open D4FluxFiniteRankIndexDispersion
open D4FluxInterstackFirstLevelBarrier
open D4FluxSignedIndexGroundWitness (witness balanced ground)
def separated {N:ℕ} (m:Flux N) (δ:ℤ):Prop:=∀i j,m i≠m j→δ≤|m i-m j|
def noOppositeAtGap {N:ℕ} (m:Flux N) (δ:ℤ):Prop:=
  ∀i j,|m i-m j|=δ→¬(0<m i ∧ m j<0)
def containsCrossing {N:ℕ} (m:Flux N) (xs:List (Mode N)):Prop:=∃x∈xs,cross m x=true
theorem rough {N:ℕ} {m:Flux N} {δ:ℤ} (sep:separated m δ) (x:Mode N) (c:cross m x=true):4*δ-2≤loss m x := by
  have h:=sep (endpoints x).1 (endpoints x).2 (of_decide_eq_true c)
  cases x with
  | matter i j r f s b=>
    change δ≤|m i-m j| at h
    have a:=bounds (m i);have b:=bounds (m j)
    cases r <;>cases f <;>simp [loss,degree,score,orientation,matterScore,matterDegree] <;>omega
  | vector b i j=>
    change δ≤|m i-m j| at h
    change 4*δ-2≤4*|m i-m j|-(sign (m i)-sign (m j))
    have a:=bounds (m i);have b:=bounds (m j);omega
theorem improved {N:ℕ} {m:Flux N} {δ:ℤ} (sep:separated m δ) (same:noOppositeAtGap m δ) (x:Mode N)
    (c:cross m x=true):4*δ-1≤loss m x := by
  have h:=sep (endpoints x).1 (endpoints x).2 (of_decide_eq_true c)
  cases x with
  | matter i j r f s b=>
    change δ≤|m i-m j| at h
    have a:=bounds (m i);have b:=bounds (m j)
    cases r <;>cases f <;>simp [loss,degree,score,orientation,matterScore,matterDegree] <;>omega
  | vector b i j=>
    change δ≤|m i-m j| at h
    change 4*δ-1≤4*|m i-m j|-(sign (m i)-sign (m j))
    rcases eq_or_lt_of_le h with h|h
    · have o:=same i j h.symm
      unfold sign;split_ifs <;>omega
    · have a:=bounds (m i);have b:=bounds (m j);omega
theorem many {N:ℕ} (m:Flux N) (xs:List (Mode N)) (d:ℤ)
    (h:∀x,cross m x=true→d≤loss m x):d*((xs.filter (cross m)).length:ℤ)≤excess m xs := by
  induction xs with
  | nil=>simp [excess]
  | cons x xs ih=>
    cases c:cross m x with
    | false=>
      have n:=nonnegative m x;simp [List.filter_cons,c,excess] at ih ⊢;omega
    | true=>
      have n:=h x c
      simp only [List.filter_cons,c,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one,excess,List.map_cons,List.sum_cons,mul_add,mul_one]
      unfold excess at ih;omega
theorem at_least_two {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (c:containsCrossing m xs):
    2≤((xs.filter (cross m)).length:ℤ) := by
  obtain ⟨x,h,c⟩:=c
  have mem:x∈xs.filter (cross m):=List.mem_filter.mpr ⟨h,c⟩
  have p:=List.length_pos_iff.mpr (List.ne_nil_of_mem mem);have z:=no_isolated_edge H;omega
theorem lower {N:ℕ} {k δ:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (hδ:1≤δ)
    (sep:separated m δ) (c:containsCrossing m xs):8*δ-4≤excess m xs := by
  have v:=many m xs _ (rough sep)
  have w:=mul_le_mul_of_nonneg_left (at_least_two H c) (show 0≤4*δ-2 by omega);linarith
theorem stronger {N:ℕ} {k δ:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (hδ:1≤δ)
    (sep:separated m δ) (o:noOppositeAtGap m δ) (c:containsCrossing m xs):8*δ≤excess m xs := by
  have v:=many m xs _ (improved sep o)
  have w:=mul_le_mul_of_nonneg_left (at_least_two H c) (show 0≤4*δ-1 by omega)
  have w':8*δ-2≤excess m xs:=by linarith
  have d:=spacing H;omega
def rootPair {N:ℕ} (i j:Fin N) (xs:List (Mode N)):List (Mode N):=.vector false i j :: .vector false j i :: xs
theorem neutral_pair {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (i j:Fin N):
    Gauss k m (rootPair i j xs) := by
  intro b c;have E:=H b c
  cases b <;>simp [total,rootPair,charge] at E ⊢ <;>omega
theorem pair_degree {N:ℕ} (m:Flux N) (xs:List (Mode N)) (i j:Fin N):
    indexDegree4 m (rootPair i j xs)=indexDegree4 m xs+8*|m i-m j| := by
  simp [indexDegree4,rootPair,degree,vectorDegree,abs_sub_comm (m j) (m i)];ring
theorem attained {N:ℕ} (k:ℕ) (m:Flux N) (i j:Fin N) (ne:m i≠m j):
    ∃xs:List (Mode N),Gauss k m xs ∧ containsCrossing m xs ∧ excess m xs=8*|m i-m j| := by
  let xs:=rootPair i j (witness k m)
  have g:Gauss k m xs:=neutral_pair (balanced k m) i j
  refine ⟨xs,g,⟨.vector false i j,by simp [xs,rootPair],decide_eq_true ne⟩,?_⟩
  rw [excess_eq g,pair_degree,ground];ring
end AdS4CFT3.D4FluxInterstackMagneticGap
#print axioms AdS4CFT3.D4FluxInterstackMagneticGap.stronger
#print axioms AdS4CFT3.D4FluxInterstackMagneticGap.attained
