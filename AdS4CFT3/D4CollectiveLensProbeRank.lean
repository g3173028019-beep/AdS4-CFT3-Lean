import AdS4CFT3.D4CollectiveLensKernel
import AdS4CFT3.D4CollectiveSymmetricMultiplicity

/-! # Point separation is not completeness of the charge-k KK multiplet

Determine the linear rank of the sixteen orbit-separating coordinates
inside the holomorphic degree-k modes. At k=1 or 2 they span the
entire homogeneous space (ranks 4 and 10). From k=3 onward all
sixteen become independent but additional physical KK polarizations
are missing already at degree three. This distinguishes tomography
of individual classical phase orbits from a basis for quantum
linear superpositions of modes. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveLensProbeRank
open MvPolynomial Submodule
open D4CollectiveSupercurrentColor (F)
open D4CollectiveLensSeparators (P mode height)
abbrev Slot := F×F
def exponent (d : ℕ) (I : Slot) : F→₀ℕ := Finsupp.single I.1 1+Finsupp.single I.2 d
def listMode (d : ℕ) (I : Slot) : P := mode d I.1 I.2
def sampled (d : ℕ) := span ℂ (Set.range (listMode d))
def full (d : ℕ) := homogeneousSubmodule F ℂ (d+1)

theorem single_basis (d : ℕ) (I : Slot) :
    listMode d I=monomial (exponent d I) 1 := by
  rw [listMode,mode,exponent,monomial_add_single];rfl

theorem sampled_le (d : ℕ) : sampled d≤full d := by
  apply span_le.mpr;rintro _ ⟨p,rfl⟩
  exact height d p.1 p.2

theorem full_rank (d : ℕ) : Module.finrank ℂ (full d)=(d+4).choose 3 := by
  exact D4CollectiveSymmetricMultiplicity.polynomial_rank 3 (d+1)

/-- For d≥2 the dominant multiplicity pinpoints j even if i=j.
Cancelling that component subsequently identifies i. -/
theorem large_injective {d : ℕ} (h : 2≤d) : Function.Injective (exponent d) := by
  rintro ⟨i,j⟩ ⟨k,m⟩ e
  have eq:Finsupp.single i 1+Finsupp.single j d=Finsupp.single k 1+Finsupp.single m d:=e
  have jm:j=m:=by
    by_contra z
    have t:=congrArg (fun s:F→₀ℕ=>s j) eq
    simp only [Finsupp.add_apply,Finsupp.single_apply,ite_eq_left (Eq.refl j),
      ite_eq_right (Ne.symm z)] at t
    split_ifs at t <;> omega
  subst m
  have single:Finsupp.single i 1=Finsupp.single k (1:ℕ):=add_right_cancel eq
  have ik:=Finsupp.single_left_injective (by decide : (1:ℕ)≠0) single
  exact Prod.ext ik rfl

theorem li_of_distinct {A : Type*} (d : ℕ) (s : A→Slot)
    (inj : Function.Injective (exponent d ∘ s)) :
    LinearIndependent ℂ (fun a=>listMode d (s a)) := by
  have eq:(fun a=>listMode d (s a))=(basisMonomials F ℂ) ∘ (exponent d ∘ s):=by
    funext a;exact single_basis _ _
  rw [eq];exact (basisMonomials F ℂ).linearIndependent.comp _ inj

theorem large_rank {d : ℕ} (h : 2≤d) : Module.finrank ℂ (sampled d)=16 := by
  have li:LinearIndependent ℂ (listMode d):=li_of_distinct d id (large_injective h)
  rw [sampled,finrank_span_eq_card li];decide

theorem linear_rank : Module.finrank ℂ (sampled 0)=4 := by
  have s:Set.range (listMode 0)=Set.range (X : F→P):=by
    ext p;constructor
    · rintro ⟨⟨i,j⟩,rfl⟩;exact ⟨i,by simp [listMode,mode]⟩
    · rintro ⟨i,rfl⟩;exact ⟨(i,i),by simp [listMode,mode]⟩
  rw [sampled,s,finrank_span_eq_card (MvPolynomial.linearIndependent_X (σ:=F) (R:=ℂ))]
  decide

abbrev Upper := {p : Slot // p.1≤p.2}
theorem order_two : Function.Injective (exponent 1 ∘ (Subtype.val:Upper→Slot)) := by
  have test:∀ a b : Upper,(∀ i : F,
      (if i=a.val.1 then 1 else 0:ℕ)+(if i=a.val.2 then 1 else 0)=
      (if i=b.val.1 then 1 else 0:ℕ)+(if i=b.val.2 then 1 else 0)) → a=b:=by decide +kernel
  intro a b e;apply test;intro i
  simpa [exponent,Function.comp_apply,Finsupp.single_apply] using congrArg (fun s:F→₀ℕ=>s i) e

theorem quad_rank : Module.finrank ℂ (sampled 1)=10 := by
  have s:Set.range (listMode 1)=Set.range (fun p : Upper=>listMode 1 p.val):=by
    ext p;constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      rcases le_total i j with h|h
      · exact ⟨⟨(i,j),h⟩,rfl⟩
      · exact ⟨⟨(j,i),h⟩,by simp [listMode,mode,mul_comm]⟩
    · rintro ⟨a,rfl⟩;exact ⟨a.val,rfl⟩
  rw [sampled,s,finrank_span_eq_card (li_of_distinct 1 Subtype.val order_two)]
  decide +kernel

theorem high_codimension {d : ℕ} (h : 2≤d) :
    Module.finrank ℂ (sampled d)<Module.finrank ℂ (full d) := by
  rw [large_rank h,full_rank]
  have q:=Nat.choose_le_choose 3 (show 6≤d+4 by omega)
  have n:16<Nat.choose 6 3:=by decide
  exact n.trans_le q

/-- Already four independent cubic amplitudes are not needed for
the classical separation, yet are needed in a complete multiplet. -/
theorem first_gap : Module.finrank ℂ (sampled 2)=16 ∧ Module.finrank ℂ (full 2)=20 := by
  rw [large_rank (by decide : 2≤2),full_rank];decide

theorem spans_exactly (d : ℕ) : sampled d=full d ↔ d≤1 := by
  constructor
  · intro eq
    by_contra n
    have h:=high_codimension (d:=d) (by omega)
    rw [eq] at h;exact lt_irrefl _ h
  · intro n
    letI : Module.Finite ℂ (full d):=Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg F ℂ (d+1))
    apply Submodule.eq_of_le_of_finrank_le (sampled_le d)
    interval_cases d
    · rw [linear_rank,full_rank];decide
    · rw [quad_rank,full_rank];decide

end AdS4CFT3.D4CollectiveLensProbeRank
#print axioms AdS4CFT3.D4CollectiveLensProbeRank.spans_exactly
#print axioms AdS4CFT3.D4CollectiveLensProbeRank.first_gap
