import AdS4CFT3.D4FluxActualSchurSignedPowerTransition
import Mathlib.GroupTheory.Perm.Fin

/-! # Exact finite-N Pauli crossing count and the sign of a valid jump

The sorted occupied levels after a positive one-particle jump are
obtained by cycling the contiguous segment from the old position i to
the unique new position j. We prove the sorting permutation is exactly
the actual finite cycle, with all unaffected entries fixed, and hence
its determinant sign is (-1)^(j-i). The sign is not inserted as a
separate combinatorial convention. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurCrossingParity
open D4FluxHalfBPSFermiSea
open D4FluxActualDressedAlternantPieri (Profile raise)
open D4FluxActualSchurSignedPowerTransition (shifted Valid reorderedSign)
open D4FluxActualAlternatingCoefficientChamber (signC)
def landingSet {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ):Finset (Fin N):=
  Finset.univ.filter (fun l=>u.val l≤u.val i+d)
theorem source_mem {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ):
    i∈landingSet u i d:=by simp [landingSet]
def landing {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ):Fin N:=
  (landingSet u i d).max' ⟨i,source_mem u i d⟩
theorem source_le_landing {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ):
    i≤landing u i d:=(landingSet u i d).le_max' i (source_mem _ _ _)
theorem old_le_target {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ):
    u.val (landing u i d)≤u.val i+d:=by
  have E:landing u i d∈landingSet u i d:=Finset.max'_mem _ _
  simpa [landingSet] using E
theorem above_landing {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ) (l:Fin N)
    (h:landing u i d<l):u.val i+d<u.val l:=by
  by_contra! H
  have E:l∈landingSet u i d:=by simp [landingSet,H]
  exact not_le_of_gt h ((landingSet u i d).le_max' l E)
theorem below_landing {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ)
    (h:Function.Injective (raise u.val d i)) (l:Fin N)
    (h₁:i<l) (h₂:l≤landing u i d):u.val l<u.val i+d:=by
  have L: u.val l≤u.val i+d:=(u.property.monotone h₂).trans (old_le_target u i d)
  apply lt_of_le_of_ne L
  intro E
  have H:raise u.val d i l=raise u.val d i i:=by simp [raise,h₁.ne',E]
  exact h₁.ne (h H).symm
theorem cycle_index {N:ℕ} (i j l:Fin N) (h:i≤j) (ne:l≠j):
    (Fin.cycleIcc i j l).val=if i≤l ∧ l<j then l.val+1 else l.val:=by
  letI : NeZero N := i.neZero
  by_cases A : l < i
  · rw [Fin.cycleIcc_of_lt A]
    simp [A.not_ge]
  · have B:i≤l:=le_of_not_gt A
    by_cases C:l<j
    · rw [Fin.cycleIcc_of_ge_of_lt B C,if_pos ⟨B,C⟩]
      have E:l.val+1<N:=lt_of_le_of_lt (Nat.succ_le_of_lt C) j.isLt
      exact Fin.val_add_one_of_lt' E
    · have D:j<l:=lt_of_le_of_ne (le_of_not_gt C) ne.symm
      rw [Fin.cycleIcc_of_gt D]
      simp [C]
theorem off_target_index {N:ℕ} (i j l:Fin N) (h:i≤j) (ne:l≠j):
    Fin.cycleIcc i j l≠i:=by
  intro E
  have T:=congrArg Fin.val E
  rw [cycle_index i j l h ne] at T
  split_ifs at T with A
  · have H:i.val≤l.val:=A.1;omega
  · have H:l=i:=Fin.ext T
    subst l
    apply A
    exact ⟨le_rfl,lt_of_le_of_ne h ne⟩
theorem cycle_increasing_off_target {N:ℕ} (i j a b:Fin N) (h:i≤j)
    (ha:a≠j) (hb:b≠j) (H:a<b):
    Fin.cycleIcc i j a<Fin.cycleIcc i j b:=by
  change (Fin.cycleIcc i j a).val<(Fin.cycleIcc i j b).val
  rw [cycle_index i j a h ha,cycle_index i j b h hb]
  have h':a.val<b.val:=H
  split_ifs with A B C
  · omega
  · have A':a.val<j.val:=A.2
    have I:i.val≤a.val:=A.1
    have bJ:b.val≠j.val:=fun e=>hb (Fin.ext e)
    by_contra! Z
    apply B
    exact ⟨le_of_lt (lt_of_le_of_lt A.1 H),by change b.val<j.val;omega⟩
  · omega
  · omega
theorem cycle_sorts_shift {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ)
    (h:Function.Injective (raise u.val d i)):
    StrictMono (raise u.val d i ∘ Fin.cycleIcc i (landing u i d)):=by
  let j:=landing u i d
  have ij:i≤j:=source_le_landing u i d
  letI : NeZero N := i.neZero
  intro a b ab
  change raise u.val d i (Fin.cycleIcc i j a)<raise u.val d i (Fin.cycleIcc i j b)
  by_cases B:b=j
  · subst b
    rw [Fin.cycleIcc_of_last ij]
    have ne:=off_target_index i j a ij ab.ne
    simp only [raise,ite_true,if_neg ne,add_zero]
    by_cases A : a < i
    · rw [Fin.cycleIcc_of_lt A]
      exact lt_of_lt_of_le (u.property A) (Nat.le_add_right _ _)
    · have I:i≤a:=le_of_not_gt A
      rw [Fin.cycleIcc_of_ge_of_lt I ab]
      have E:(a+1).val=a.val+1:=
        Fin.val_add_one_of_lt' (lt_of_le_of_lt (Nat.succ_le_of_lt ab) j.isLt)
      apply below_landing u i d h
      · change i.val<(a+1).val;rw [E];exact Nat.lt_succ_of_le I
      · change (a+1).val≤j.val;rw [E];exact Nat.succ_le_of_lt ab
  · by_cases A:a=j
    · subst a
      rw [Fin.cycleIcc_of_last ij,Fin.cycleIcc_of_gt ab]
      have E:i≠b:=(lt_of_le_of_lt ij ab).ne
      simp only [raise,ite_true,if_neg E.symm,add_zero]
      exact above_landing u i d b ab
    · simp only [raise,if_neg (off_target_index i j a ij A),if_neg (off_target_index i j b ij B),add_zero]
      exact u.property (cycle_increasing_off_target i j a b ij A B ab)
theorem actual_sort_cycle {N:ℕ} (u:Occupation N) (i:Fin N) (d:ℕ)
    (h:Function.Injective (raise u.val d i)):
    Tuple.sort (raise u.val d i)=Fin.cycleIcc i (landing u i d):=by
  have H:raise u.val d i∘Fin.cycleIcc i (landing u i d)=raise u.val d i∘Tuple.sort (raise u.val d i):=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr (cycle_sorts_shift u i d h).monotone
  apply Equiv.ext;intro l
  exact (h (congrFun H l)).symm
theorem exact_reordering_parity {N:ℕ} (m:GNO N) (i:Fin N) (d:ℕ)
    (h:Valid m d i):
    reorderedSign m d i=(-1:ℂ)^((landing (fill m) i d).val-i.val):=by
  unfold reorderedSign shifted signC
  rw [actual_sort_cycle (fill m) i d h,Fin.sign_cycleIcc_of_le (source_le_landing _ _ _)]
  simp [Fin.sub_val_of_le (source_le_landing (fill m) i d)]
end AdS4CFT3.D4FluxActualSchurCrossingParity
#print axioms AdS4CFT3.D4FluxActualSchurCrossingParity.actual_sort_cycle
#print axioms AdS4CFT3.D4FluxActualSchurCrossingParity.exact_reordering_parity
