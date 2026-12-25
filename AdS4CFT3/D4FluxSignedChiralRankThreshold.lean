import AdS4CFT3.ABJMHilbert

/-! # Sharp finite-rank stability bound in the conventional N=2 chiral polarization

The nonzero primitive invariant row of minimum degree is a
single A or B at k=1, but a neutral AᵢBⱼ meson of degree two at
every k>1. This differs from the all-positive SU(4)-Y polynomial
grading, whose minimum is k. Adding an unexcited brane is thus a
bijection on the actual Weyl-invariant chiral quadratic (more
generally degree-d) coefficient whenever d < minDegree(k)(N+1).
At the first excluded degree a configuration of N+1 minimal rows
has no zero row and cannot be obtained by padding. All statements
are for the vacuum-coordinate ring unless explicitly matched to
an ordinary superconformal-index coefficient elsewhere. -/
noncomputable section
namespace AdS4CFT3.D4FluxSignedChiralRankThreshold
open ABJM.Hilbert
def minimum (k:ℕ):ℕ:=if k=1 then 1 else 2
theorem nonzero_degree {k:ℕ} [NeZero k] (r:Row) (N:r≠0) (H:(k:ℤ)∣chiralCharge r):minimum k≤rowWeight r := by
  have positive:0<rowWeight r:=Nat.pos_of_ne_zero (N ∘ rowWeight_eq_zero.mp)
  by_cases K:k=1
  · simp [minimum,K];omega
  · rw [minimum,if_neg K];by_contra! lt
    have eq:rowWeight r=1:=by omega
    have e:=plus_add_minus r;rw [eq] at e
    have sign:chiralCharge r=1 ∨chiralCharge r= -1:=by unfold chiralCharge;omega
    have div:(k:ℤ)∣1:=by rcases sign with e|e <;>simpa [e] using H
    have two:1<k:=by have h:=NeZero.pos k;omega
    have one:(k:ℤ)≤1:=Int.le_of_dvd (by decide) div;omega
theorem total {k:ℕ} [NeZero k] (s:Multiset Row) (Z:(0:Row)∉s) (A:∀r∈s,(k:ℤ)∣chiralCharge r):
    minimum k*s.card≤totalWeight s := by
  induction s using Multiset.induction with
  | empty=>simp [totalWeight]
  | cons r s ih=>
    have R:r≠0:=fun e=>Z (e ▸ Multiset.mem_cons_self r s)
    have I:=nonzero_degree r R (A r (Multiset.mem_cons_self ..))
    have S:=ih (fun e=>Z (Multiset.mem_cons_of_mem e)) (fun a ha=>A a (Multiset.mem_cons_of_mem ha))
    rw [Multiset.card_cons,Nat.mul_succ,totalWeight_cons];omega
theorem zero_allowed (k:ℕ):(k:ℤ)∣chiralCharge 0:=by simp [chiralCharge,plusDegree,minusDegree]
def extend (n k d:ℕ) (L:ChiralPatterns n k d):ChiralPatterns (n+1) k d:=by
  refine ⟨pad n 1 d L.val,?_⟩;intro r h
  change r∈(0:Row)::ₘL.val.val.val at h;rcases Multiset.mem_cons.mp h with rfl|h
  · exact zero_allowed k
  · exact L.property r h
theorem injective (n k d:ℕ):Function.Injective (extend n k d) := by
  intro L M h;apply Subtype.ext;apply pad_injective n 1 d;exact congrArg Subtype.val h
theorem bijective {n k d:ℕ} [NeZero k] (D:d<minimum k*(n+1)):Function.Bijective (extend n k d) := by
  refine ⟨injective n k d,?_⟩;intro L
  obtain ⟨w,reg⟩:=(pattern_iff _ _ _ _).mp L.val.property
  have h:(0:Row)∈L.val.val.val:=by
    by_contra N;have q:=total L.val.val.val N L.property;rw [L.val.val.property,w] at q;omega
  obtain ⟨s,e⟩:=Multiset.exists_cons_of_mem h
  let M:Sym Row n:=⟨s,by have c:=L.val.val.property;rw [e,Multiset.card_cons] at c;omega⟩
  have H:M∈Patterns n 1 d:=by
    apply (pattern_iff _ _ _ _).2
    rw [e,totalWeight_cons,rowWeight_zero,zero_add] at w;exact ⟨w,fun _ _=>one_dvd _⟩
  let u:Patterns n 1 d:=⟨M,H⟩
  have A:signedAdmits k u:=by intro r hr;apply L.property r;rw [e];exact Multiset.mem_cons_of_mem hr
  exact ⟨⟨u,A⟩,Subtype.ext (Subtype.ext (Subtype.ext e.symm))⟩
abbrev count (n k d:ℕ) [NeZero k]:ℕ:=Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions n k d))
theorem stable {n k d:ℕ} [NeZero k] (D:d<minimum k*(n+1)):count n k d=count (n+1) k d:=by
  unfold count;rw [signed_finiteN_hilbert,signed_finiteN_hilbert];exact Fintype.card_congr (Equiv.ofBijective _ (bijective D))
theorem all_ranks {n m k d:ℕ} [NeZero k] (M:n≤m) (D:d<minimum k*(n+1)):count n k d=count m k d:=by
  induction m,M using Nat.le_induction with
  | base=>rfl
  | succ m M ih=>
    exact ih.trans (stable (lt_of_lt_of_le D (Nat.mul_le_mul_left _ (Nat.succ_le_succ M))))
def light (k:ℕ):Row:=if k=1 then ![1,0,0,0] else ![1,0,1,0]
theorem mass (k:ℕ):rowWeight (light k)=minimum k:=by
  by_cases K:k=1 <;>simp [light,minimum,K,rowWeight,Fin.sum_univ_four]
theorem admits_light (k:ℕ):(k:ℤ)∣chiralCharge (light k):=by
  by_cases K:k=1
  · subst k;simp
  · have P:plusDegree (![1,0,1,0]:Row)=1:=by decide
    have M:minusDegree (![1,0,1,0]:Row)=1:=by decide
    simp [light,K,chiralCharge,P,M]
theorem not_zero (k:ℕ):light k≠0:=by intro h;have e:=congrFun h 0;by_cases K:k=1 <;>simp [light,K] at e
def firstNew (n k:ℕ):ChiralPatterns (n+1) k (minimum k*(n+1)):=by
  let a:Sym Row (n+1):=⟨Multiset.replicate (n+1) (light k),by simp⟩
  have H:a∈Patterns (n+1) 1 (minimum k*(n+1)):=by
    apply (pattern_iff _ _ _ _).2
    refine ⟨?_,fun _ _=>one_dvd _⟩;simp [a,totalWeight,mass,Nat.mul_comm] <;>ring
  refine ⟨⟨a,H⟩,?_⟩;intro r h
  change r∈Multiset.replicate (n+1) (light k) at h
  rw [Multiset.eq_of_mem_replicate h];exact admits_light k
theorem missed (n k:ℕ) (u:ChiralPatterns n k (minimum k*(n+1))):extend _ _ _ u≠firstNew n k:=by
  intro E;have e:=congrArg (fun t:ChiralPatterns (n+1) k (minimum k*(n+1))=>t.val.val.val) E
  change (0:Row)::ₘu.val.val.val=Multiset.replicate (n+1) (light k) at e
  have h:(0:Row)∈Multiset.replicate (n+1) (light k):=e ▸ Multiset.mem_cons_self _ _
  exact not_zero k (Multiset.eq_of_mem_replicate h).symm
theorem sharp (n k:ℕ) [NeZero k]:count n k (minimum k*(n+1))<count (n+1) k (minimum k*(n+1)):=by
  unfold count;rw [signed_finiteN_hilbert,signed_finiteN_hilbert]
  apply Fintype.card_lt_of_injective_not_surjective _ (injective ..)
  intro S;obtain ⟨u,e⟩:=S (firstNew n k);exact missed n k u e
end AdS4CFT3.D4FluxSignedChiralRankThreshold
#print axioms AdS4CFT3.D4FluxSignedChiralRankThreshold.sharp
