import AdS4CFT3.D4FluxActualResidualHilbertSpace
import AdS4CFT3.D4FluxActualResidualOccupancyLabels
import AdS4CFT3.D4FluxActualVeroneseBraneLetters

/-! # Exact finite-rank exclusion and large-N stabilization

At positive topological charge J the actual level-k holomorphic
Cartan ring has total matter degree kJ. Every nonzero occupied row
has weight at least k. Thus at most J branes can be occupied.
Adding a zero row embeds the true orbit labels at rank N into
those at rank N+1. When N≥J this is a bijection, since every
target label contains a zero row which may be removed. When N<J,
a genuine allowed target multiset with N+1 positive rows makes the
embedding non-surjective. This derives the finite-rank cutoff and
stable holomorphic multiparticle count from actual coefficient
spaces, not a large-N asymptotic estimate. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicFiniteRankStability
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet Label bagWeight)
open D4FluxActualResidualHilbertSpace (sector actual_hilbert_coefficient)
open D4FluxActualResidualOccupancyLabels (weightHom)
open D4FluxActualMultiflavorResidualRing (Row weight)
open D4FluxActualVeroneseBraneLetters (weight_zero_iff)
local instance (k D:ℕ):DecidableEq (RowAlphabet k D):=Classical.decEq _
variable (k D:ℕ)
def emptyRow:RowAlphabet k D:=⟨0,by simp [weight],by simp [weight]⟩
theorem empty_weight:weight (emptyRow k D).val=0:=by simp [emptyRow,weight]
theorem row_nonempty_positive (r:RowAlphabet k D) (h:r≠emptyRow k D):0<weight r.val:=by
  by_contra! Z
  have E:weight r.val=0:=Nat.eq_zero_of_le_zero Z
  exact h (Subtype.ext ((weight_zero_iff r.val).mp E))
theorem nonempty_weight_ge (hk:0<k) (r:RowAlphabet k D) (h:r≠emptyRow k D):
    k≤weight r.val:=by
  obtain ⟨m,H⟩:=r.property.1
  have T:=row_nonempty_positive k D r h
  rw [H] at T ⊢
  have M:1≤m:=by
    by_contra! C
    have E:m=0:=by omega
    rw [E,mul_zero] at T
    omega
  simpa using Nat.mul_le_mul_left k M
theorem nonempty_multiset_weight (hk:0<k) (s:Multiset (RowAlphabet k D))
    (H:emptyRow k D∉s):
    k*s.card≤weightHom k D s:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s IH=>
    have A:a≠emptyRow k D:=fun E=>H (by simp [E])
    have B:emptyRow k D∉s:=fun E=>H (by simp [E])
    have W:weightHom k D (a::ₘs)=weight a.val+weightHom k D s:=by
      change (Multiset.map (fun r=>weight r.val) (a::ₘs)).sum=_
      change (Multiset.map (fun r=>weight r.val) (a::ₘs)).sum=weight a.val+(Multiset.map (fun r=>weight r.val) s).sum
      simp
    rw [Multiset.card_cons,W,Nat.mul_succ]
    have P:=nonempty_weight_ge k D hk a A
    have Q:=IH B
    omega
def grow {N:ℕ} (s:Label N k D):Label (N+1) k D:=
  ⟨⟨emptyRow k D::ₘs.val.val,by simp [s.val.property]⟩,by
    change (Multiset.map (fun r=>weight r.val) (emptyRow k D::ₘs.val.val)).sum=D
    rw [Multiset.map_cons,Multiset.sum_cons,empty_weight,zero_add]
    exact s.property⟩
theorem grow_injective (N:ℕ):Function.Injective (grow k D (N:=N)):=by
  intro s t H
  apply Subtype.ext
  apply Subtype.ext
  exact (Multiset.cons_inj_right _).mp (congrArg (fun s:Label (N+1) k D=>s.val.val) H)
theorem grow_has_empty {N:ℕ} (s:Label N k D):emptyRow k D∈(grow k D s).val.val:=by simp [grow]
theorem stable_empty (N J:ℕ) (hk:0<k) (h:J≤N)
    (s:Label (N+1) k (k*J)):
    emptyRow k (k*J)∈s.val.val:=by
  by_contra H
  have E:=nonempty_multiset_weight k (k*J) hk s.val.val H
  rw [s.val.property] at E
  change k*(N+1)≤bagWeight s.val at E
  rw [s.property] at E
  have J' := Nat.le_of_mul_le_mul_left E hk
  omega
theorem grow_surjective_stable (N J:ℕ) (hk:0<k) (h:J≤N):
    Function.Surjective (grow k (k*J) (N:=N)):=by
  intro s
  let r:=emptyRow k (k*J)
  have R:r∈s.val.val:=stable_empty k N J hk h s
  let t:=s.val.val.erase r
  have E:r::ₘt=s.val.val:=Multiset.cons_erase R
  have C:t.card=N:=by
    have H:=congrArg Multiset.card E
    rw [Multiset.card_cons,s.val.property] at H
    omega
  have W:(Multiset.map (fun r:RowAlphabet k (k*J)=>weight r.val) t).sum=k*J:=by
    have H:=s.property
    change (Multiset.map (fun r:RowAlphabet k (k*J)=>weight r.val) s.val.val).sum=k*J at H
    rw [←E,Multiset.map_cons,Multiset.sum_cons,show weight r.val=0 from empty_weight k (k*J),zero_add] at H
    exact H
  refine ⟨⟨⟨t,C⟩,W⟩,?_⟩
  exact Subtype.ext (Subtype.ext E)
theorem actual_rank_stable (N J:ℕ) [NeZero k] (h:J≤N):
    Module.finrank ℂ (sector N k (k*J))=Module.finrank ℂ (sector (N+1) k (k*J)):=by
  rw [actual_hilbert_coefficient,actual_hilbert_coefficient]
  exact Fintype.card_congr (Equiv.ofBijective (grow k (k*J))
    ⟨grow_injective k (k*J) N,grow_surjective_stable k N J (Nat.pos_of_ne_zero (NeZero.ne k)) h⟩)
def axisRow (m:ℕ) (h:k*m≤D):RowAlphabet k D:=
  ⟨fun a=>if a=0 then k*m else 0,by
    have E:weight (fun a:Fin 4=>if a=0 then k*m else 0)=k*m:=by simp [weight]
    rw [E];exact ⟨⟨m,rfl⟩,h⟩⟩
theorem axisRow_weight (m:ℕ) (h:k*m≤D):weight (axisRow k D m h).val=k*m:=by
  simp [axisRow,weight]
theorem strict_below_cutoff (N J:ℕ) (hk:0<k) (h:N<J):
    ¬Function.Surjective (grow k (k*J) (N:=N)):=by
  let r:=axisRow k (k*J) 1 (by simpa using Nat.mul_le_mul_left k (by omega:1≤J))
  let q:=axisRow k (k*J) (J-N) (Nat.mul_le_mul_left k (by omega))
  have Wr:weight r.val=k:=by simp [r,axisRow_weight]
  have Wq:weight q.val=k*(J-N):=axisRow_weight _ _ _ _
  have R:r≠emptyRow k (k*J):=by
    intro E;rw [E,empty_weight] at Wr;omega
  have Q:q≠emptyRow k (k*J):=by
    intro E;rw [E,empty_weight] at Wq
    have :=Nat.mul_pos hk (by omega:0<J-N)
    omega
  let s:Label (N+1) k (k*J):=⟨⟨q::ₘMultiset.replicate N r,by simp⟩,by
    change (Multiset.map (fun x=>weight x.val) (q::ₘMultiset.replicate N r)).sum=k*J
    rw [Multiset.map_cons,Multiset.map_replicate,Multiset.sum_cons,Multiset.sum_replicate,Wr,Wq]
    simp only [nsmul_eq_mul]
    change k*(J-N)+N*k=k*J
    rw [mul_comm N k,←mul_add,Nat.sub_add_cancel (by omega)]⟩
  intro surj
  obtain ⟨t,E⟩:=surj s
  have G:=grow_has_empty k (k*J) t
  rw [E] at G
  change emptyRow k (k*J)∈q::ₘMultiset.replicate N r at G
  have W:=Multiset.mem_cons.mp G
  rcases W with E | H
  · exact Q E.symm
  · exact R (Multiset.mem_replicate.mp H).2.symm
theorem actual_rank_strict (N J:ℕ) [NeZero k] (h:N<J):
    Module.finrank ℂ (sector N k (k*J))<Module.finrank ℂ (sector (N+1) k (k*J)):=by
  rw [actual_hilbert_coefficient,actual_hilbert_coefficient]
  exact Fintype.card_lt_of_injective_not_surjective (grow k (k*J)) (grow_injective k (k*J) N)
    (strict_below_cutoff k N J (Nat.pos_of_ne_zero (NeZero.ne k)) h)
end AdS4CFT3.D4FluxActualHolomorphicFiniteRankStability
#print axioms AdS4CFT3.D4FluxActualHolomorphicFiniteRankStability.actual_rank_stable
#print axioms AdS4CFT3.D4FluxActualHolomorphicFiniteRankStability.actual_rank_strict
