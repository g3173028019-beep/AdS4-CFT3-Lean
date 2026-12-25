import AdS4CFT3.D4FluxAllRankSignedIndexGround

/-! # Integral level spacing above any matched signed GNO ground

Even though matter exponents are half-integral, color Gauss balance
fixes the fractional part of the Fock degree. The excess index
exponent is a nonnegative *integer*. A separate estimate counts
cross-flux particles and roots through the exact signed calibration
deficit, needed to control the first relative level. -/
namespace AdS4CFT3.D4FluxFiniteRankIndexDispersion
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
def endpoints {N:ℕ}:Mode N→Fin N×Fin N
  | .matter i j _ _ _ _=>(i,j)
  | .vector _ i j=>(i,j)
def cross {N:ℕ} (m:Flux N) (x:Mode N):Bool:=decide (m (endpoints x).1≠m (endpoints x).2)
def loss {N:ℕ} (m:Flux N) (x:Mode N):ℤ:=degree m x-score m x
def excess {N:ℕ} (m:Flux N) (xs:List (Mode N)):ℤ:=(xs.map (loss m)).sum
theorem nonnegative {N:ℕ} (m:Flux N) (x:Mode N):0≤loss m x:=sub_nonneg.mpr (estimate m x)
theorem excess_eq {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs):
    excess m xs=indexDegree4 m xs-2*k*(∑i,|m i|) := by
  have E:(xs.map (loss m)).sum=(xs.map (degree m)).sum-(xs.map (score m)).sum:=by
    clear H
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp only [List.map_cons,List.sum_cons,loss];rw [ih];ring
  have z:D4FluxBareCasimirCuts.epsilon m m=0:=(D4FluxBareCasimirMatching.match_iff m m).mpr ⟨Equiv.refl _,fun _=>rfl⟩
  rw [excess,E,indexDegree4,z,gauss_score H];ring
theorem cross_charge {N:ℕ} (m:Flux N) (x:Mode N) (h:cross m x=true):3≤loss m x := by
  cases x with
  | matter i j r f t b=>
    have ne:m i≠m j:=of_decide_eq_true h
    have ab:=abs_pos.mpr (sub_ne_zero.mpr ne);have u:=bounds (m i);have v:=bounds (m j)
    cases r <;>cases f <;>simp [loss,score,degree,matterScore,matterDegree,orientation] <;>omega
  | vector b i j=>
    have ne:m i≠m j:=of_decide_eq_true h
    change 3≤4*|m i-m j|-(sign (m i)-sign (m j))
    rcases lt_or_gt_of_ne ne with u|u
    · rw [abs_of_neg (sub_neg.mpr u)];unfold sign;split_ifs <;>omega
    · rw [abs_of_pos (sub_pos.mpr u)];unfold sign;split_ifs <;>omega
theorem cost_of_crossings {N:ℕ} (m:Flux N) (xs:List (Mode N)):
    3*((xs.filter (cross m)).length:ℤ)≤excess m xs := by
  induction xs with
  | nil=>simp [excess]
  | cons x xs ih=>
    by_cases c:cross m x=true
    · have h:=cross_charge m x c
      simp only [List.filter_cons,c,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one,excess,List.map_cons,List.sum_cons]
      unfold excess at ih;omega
    · have h:=nonnegative m x
      simp only [List.filter_cons,c,Bool.false_eq_true,ite_false,excess,List.map_cons,List.sum_cons]
      unfold excess at ih;omega
def center {N:ℕ}:Mode N→ℤ
  | .matter _ _ r _ _ _=>orientation r
  | .vector _ _ _=>0
theorem traced {N:ℕ} (x:Mode N):(∑i,charge x false i)=center x := by
  cases x with
  | matter i j r f t b=>simp [charge,center,unit,mul_ite]
  | vector b i j=>cases b <;>simp [charge,center,unit,Finset.sum_sub_distrib]
theorem total_center {N:ℕ} (xs:List (Mode N)):(xs.map center).sum=∑i,total xs false i := by
  induction xs with
  | nil=>simp [total]
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,ih,←traced x]
    unfold total;simp [Finset.sum_add_distrib]
theorem graded_center {N:ℕ} (m:Flux N) (x:Mode N):4∣degree m x-2*center x := by
  cases x with
  | matter i j r f s b=>cases r <;>cases f <;>simp [degree,center,orientation,matterDegree] <;>omega
  | vector b i j=>simp [degree,center,vectorDegree]
theorem spacing {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs):4∣excess m xs := by
  have D:4∣(xs.map (degree m)).sum-2*(xs.map center).sum:=by
    clear H
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp only [List.map_cons,List.sum_cons];have q:=graded_center m x;omega
  have F:(xs.map center).sum=k*∑i,m i:=by
    rw [total_center,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;exact H false i
  have p:2∣(∑i,|m i|)-(∑i,m i):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.dvd_sum;intro i _;rcases le_total 0 (m i) with a|a
    · rw [abs_of_nonneg a];simp
    · rw [abs_of_nonpos a];omega
  obtain ⟨b,p⟩:=p
  have z:D4FluxBareCasimirCuts.epsilon m m=0:=(D4FluxBareCasimirMatching.match_iff m m).mpr ⟨Equiv.refl _,fun _=>rfl⟩
  rw [excess_eq H,indexDegree4,z];rw [F] at D
  obtain ⟨a,D⟩:=D;refine ⟨a-k*b,?_⟩;linear_combination D-2*k*p
end AdS4CFT3.D4FluxFiniteRankIndexDispersion
#print axioms AdS4CFT3.D4FluxFiniteRankIndexDispersion.spacing
