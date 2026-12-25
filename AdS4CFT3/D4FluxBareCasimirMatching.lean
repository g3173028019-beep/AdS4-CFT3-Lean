import AdS4CFT3.D4FluxBareCasimirCuts

/-! # Vanishing index vacuum shift detects equal GNO spectra up to Weyl

Equality of total magnetic charge alone is weaker. Vanishing of the
ABJM index Casimir shift forces matching at each magnetic weight,
including repeated, negative, and zero fluxes. We produce a genuine
permutation matching both color bases, not a pointwise identification
of their ordered labels. No positivity assumption on the input fluxes. -/
namespace AdS4CFT3.D4FluxBareCasimirMatching
open Finset
open D4FluxBareCasimirCuts
theorem window {N:ℕ} (a b:Flux N):∃L H:ℤ,inWindow a L H ∧ inWindow b L H := by
  let S:Set ℤ:=Set.range a∪Set.range b
  have f:S.Finite:=(Set.finite_range a).union (Set.finite_range b)
  obtain ⟨L,l⟩:=f.bddBelow
  obtain ⟨H,h⟩:=f.bddAbove
  exact ⟨L,H,fun i=>⟨l (Or.inl ⟨i,rfl⟩),h (Or.inl ⟨i,rfl⟩)⟩,
    fun j=>⟨l (Or.inr ⟨j,rfl⟩),h (Or.inr ⟨j,rfl⟩)⟩⟩
theorem nonneg {N:ℕ} (a b:Flux N):0≤epsilon a b := by
  obtain ⟨L,H,u,v⟩:=window a b
  rw [identity a b u v];exact Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem all_above {N:ℕ} (a:Flux N) {L H t:ℤ} (w:inWindow a L H) (h:t<L):above a t=N:=by
  have v:∀i,step t (a i)=1:=fun i=>by simp [step,lt_of_lt_of_le h (w i).1]
  simp [above,v]
theorem none_above {N:ℕ} (a:Flux N) {L H t:ℤ} (w:inWindow a L H) (h:H≤t):above a t=0:=by
  unfold above;apply Finset.sum_eq_zero;intro i _;simp [step,not_lt.mpr (le_trans (w i).2 h)]
theorem zero_counts {N:ℕ} (a b:Flux N):
    epsilon a b=0 ↔ ∀t,above a t=above b t := by
  obtain ⟨L,H,u,v⟩:=window a b
  rw [identity a b u v]
  constructor
  · intro eq t;by_cases lo:t<L
    · exact (all_above a u lo).trans (all_above b v lo).symm
    by_cases hi:t<H
    · have z:=(Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈Finset.Ico L H)=>sq_nonneg (above a i-above b i))).mp eq t
        (Finset.mem_Ico.mpr ⟨le_of_not_gt lo,hi⟩)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    · exact (none_above a u (le_of_not_gt hi)).trans (none_above b v (le_of_not_gt hi)).symm
  · intro z;simp [cuts,z]
def mult {N:ℕ} (a:Flux N) (v:ℤ):ℤ:=∑i:Fin N,if a i=v then 1 else 0
theorem jump {N:ℕ} (a:Flux N) (v:ℤ):mult a v=above a (v-1)-above a v:=by
  unfold mult above;rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
  simp only [step];split_ifs <;> omega
theorem fiber_mult {N:ℕ} (a:Flux N) (v:ℤ):mult a v=(Fintype.card {i:Fin N // a i=v}:ℤ) := by
  simp [mult,Fintype.card_subtype,Finset.sum_boole]
def matched {N:ℕ} (a b:Flux N):Prop:=∃π:Equiv.Perm (Fin N),∀i,b (π i)=a i
theorem match_iff {N:ℕ} (a b:Flux N):epsilon a b=0 ↔ matched a b := by
  rw [zero_counts];constructor
  · intro counts
    have card (v:ℤ):Fintype.card {i:Fin N//a i=v}=Fintype.card {j:Fin N//b j=v}:=by
      have h:mult a v=mult b v:=by rw [jump,jump,counts,counts]
      rw [fiber_mult,fiber_mult] at h;exact_mod_cast h
    let e:=fun v=>Fintype.equivOfCardEq (card v)
    exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨π,h⟩ t
    calc
      above a t=∑i,step t (b (π i)):=by simp [above,h]
      _=above b t:=Equiv.sum_comp π (fun i=>step t (b i))
theorem positive_iff {N:ℕ} (a b:Flux N):0<epsilon a b ↔ ¬matched a b := by
  rw [←match_iff];have h:=nonneg a b;omega
end AdS4CFT3.D4FluxBareCasimirMatching
#print axioms AdS4CFT3.D4FluxBareCasimirMatching.match_iff
