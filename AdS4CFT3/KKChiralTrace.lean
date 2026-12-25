import AdS4CFT3.ChiralProductDirac
import Mathlib.Analysis.InnerProductSpace.Spectrum
/-! The odd trace of the actual finite external KK matrix, using its
orthonormal eigenbasis and the chiral eigenspace isomorphism. -/
noncomputable section
namespace AdS4CFT3.KKChiralTrace
open ChiralProductDirac Module
open scoped BigOperators
private def copies {ι:Type*} [Fintype ι] (x:ι→ℝ) (a:ℝ):ℕ:=(Finset.univ.filter (fun i=>x i=a)).card
private theorem group_sum {ι:Type*} [Fintype ι] (x:ι→ℝ) (f:ℝ→ℂ) (S:Finset ℝ) (h:∀i,x i∈S):
    (∑a∈S,(copies x a:ℂ)*f a)=∑i,f (x i):=by
  classical
  have e (a:ℝ):(copies x a:ℂ)*f a=∑i:ι,if x i=a then f a else 0:=by rw [←Finset.sum_filter];simp [copies]
  simp_rw [e];rw [Finset.sum_comm];simp [h]
private theorem finite_pairing {ι:Type*} [Fintype ι] (x:ι→ℝ) (m:ℝ) (J:ℤ) (f:ℝ→ℂ) (odd:∀a,f (-a)= -f a)
    (delta:∀a,(copies x a:ℤ)-(copies x (-a):ℤ)=(if a=m then J else 0)-(if a= -m then J else 0)):
    ∑i,f (x i)=(J:ℂ)*f m:=by
  classical
  let S:Finset ℝ:=(Finset.univ.image x)∪(Finset.univ.image (fun i=> -x i))∪{m,-m}
  have mem (i:ι):x i∈S:=by simp [S]
  have hp:m∈S:=by simp [S]
  have hm:-m∈S:=by simp [S]
  have ns (a:ℝ) (h:a∈S):-a∈S:=by
    simp only [S,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with ((⟨i,rfl⟩|⟨i,rfl⟩)|rfl|rfl)
    · exact Or.inl (Or.inr ⟨i,rfl⟩)
    · exact Or.inl (Or.inl ⟨i,(neg_neg _).symm⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (neg_neg _))
  have flip:(∑a∈S,(copies x (-a):ℂ)*f a)= -(∑a∈S,(copies x a:ℂ)*f a):=by
    calc
      _=∑a∈S,(copies x a:ℂ)*f (-a):=by
        apply Finset.sum_bij (fun a _=>-a)
        · exact ns
        · intro a _ b _ h;exact neg_injective h
        · intro b hb;exact ⟨-b,ns b hb,neg_neg _⟩
        · intro a _;rw [neg_neg]
      _=_:=by simp_rw [odd,mul_neg,Finset.sum_neg_distrib]
  have d (a:ℝ):(copies x a:ℂ)-(copies x (-a):ℂ)=(if a=m then (J:ℂ) else 0)-(if a= -m then (J:ℂ) else 0):=by exact_mod_cast delta a
  have e:(∑a∈S,((copies x a:ℂ)-(copies x (-a):ℂ))*f a)=2*(∑i,f (x i)):=by
    simp_rw [sub_mul,Finset.sum_sub_distrib,flip,group_sum x f S mem];ring
  have q:(∑a∈S,((copies x a:ℂ)-(copies x (-a):ℂ))*f a)=2*((J:ℂ)*f m):=by
    simp_rw [d,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul];simp [hp,hm,odd];ring
  linear_combination (e.symm.trans q)/2

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A:Core E)
abbrev Slot:=Fin (Module.finrank ℂ E)
def values (m:ℝ):Slot (E:=E)→ℝ:=(coupled_herm A m).eigenvalues rfl

theorem odd_trace (m:ℝ) (hm:m≠0) (f:ℝ→ℂ) (odd:∀a,f (-a)= -f a):
    ∑i,f (values A m i)=(index A:ℂ)*f m:=by
  have counts (a:ℝ):copies (values A m) a=Module.finrank ℂ (Module.End.eigenspace (coupled A (m:ℂ)) (a:ℂ)):=by
    unfold copies;rw [←(coupled_herm A m).card_filter_eigenvalues_eq (n:=Module.finrank ℂ E) rfl (a:ℂ)]
    congr 1;ext i
    change i∈Finset.univ.filter (fun j:Slot (E:=E)=>values A m j=a) ↔ i∈Finset.univ.filter (fun j:Slot (E:=E)=>(values A m j:ℂ)=(a:ℂ))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Complex.ofReal_inj]
  apply finite_pairing _ _ _ _ odd;intro a
  rw [counts,counts,Complex.ofReal_neg]
  simpa [imbalance,←Complex.ofReal_neg] using delta A (m:ℂ) (a:ℂ) (Complex.ofReal_ne_zero.mpr hm)

theorem eigen_gap (m:ℝ) (i:Slot (E:=E)):|m|≤|values A m i|:=by
  have h:=(coupled_herm A m).hasEigenvector_eigenvectorBasis rfl i
  exact gap A h.1 h.2

end AdS4CFT3.KKChiralTrace
#print axioms AdS4CFT3.KKChiralTrace.odd_trace
