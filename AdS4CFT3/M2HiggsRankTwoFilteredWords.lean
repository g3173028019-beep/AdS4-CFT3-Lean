import AdS4CFT3.M2HiggsRankTwoPBWLeading
/-! # The physical word filtration equals the signed PBW filtration
Reduction in the physical representation can produce many lower
powers of H. We control their maximum exactly, so the PBW basis
counts genuine operator words of a given length, not merely formal
expressions with assigned degrees. -/
noncomputable section
open scoped Polynomial
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonShiftTrace.Letter MesonPBW Polynomial Finset

theorem genuine_generator_relations (l:ℝ):Relations l (generator l):=
  ⟨HE,HF l,EF l,central l⟩

theorem positive_string_degree (l:ℝ)(j:ℕ):(weightNat l j).natDegree=2*j:=by
  induction j with
  | zero=>simp [weightNat]
  | succ j ih=>
    rw [weightNat,natDegree_mul (weightNat_ne l _) (translate_nonzero _ (quad_nonzero l)),
      translated_degree,ih,(quadratic_leader l).1];omega

theorem weight_degree (l:ℝ)(j:ℤ):(weight l j).natDegree=2*j.toNat:=by
  cases j with
  | ofNat j=>exact positive_string_degree l j
  | negSucc j=>simp [weight]

/-- Word normalization proved in the existing physical PBW realization
now has a sharp length equality, not just a nonconstructive polynomial
of unknown degree. -/
theorem sharp_word_normal (l:ℝ)(w:List Letter):∃d:ℤ,∃p:ℝ[X],
    (w.map (generator l)).prod=np (generator l) d p ∧ p≠0 ∧
    p.natDegree+d.natAbs=w.length:=by
  obtain ⟨d,p,eq⟩:=word_normal (genuine_generator_relations l) w
  refine ⟨d,p,eq,?_⟩
  have h:=eq;rw [word_op,np_in_shifts] at h
  have read:=congrArg (fun T:Ops=>T.coeff (liftZ (word l w).1)) h
  simp only [read_term,ite_true] at read
  have n:=(ordered_word_top l w).1
  by_cases same:(word l w).1=d
  · rw [if_pos same] at read
    have pn:p≠0:=by intro z;rw [z,zero_mul] at read;exact n read
    refine ⟨pn,?_⟩
    have top:=(ordered_word_top l w).2.1
    rw [read,natDegree_mul pn (weight_ne l d),weight_degree] at top
    have row:=(shift_from_symbol l w).1
    rw [same] at row
    cases d with
    | ofNat j=>
      change p.natDegree+j=w.length
      change p.natDegree+2*j=yDeg w at top
      change (j:ℤ)+w.length=(yDeg w:ℤ) at row
      omega
    | negSucc j=>
      change p.natDegree+(j+1)=w.length
      change p.natDegree+2*0=yDeg w at top
      omega
  · rw [if_neg same] at read;exact (n read).elim

def filtered (l:ℝ)(n:ℕ):Submodule ℝ Ops:=
  Submodule.span ℝ {T|∃w:List Letter,w.length≤n ∧ (w.map (generator l)).prod=T}
def strictlyFiltered (l:ℝ)(n:ℕ):Submodule ℝ Ops:=
  Submodule.span ℝ {T|∃w:List Letter,w.length<n ∧ (w.map (generator l)).prod=T}
def normalWord (l:ℝ)(d:ℤ)(k:ℕ):Ops:=np (generator l) d (X^k)
def normalFilt (l:ℝ)(n:ℕ):Submodule ℝ Ops:=
  Submodule.span ℝ {T|∃d:ℤ,∃k:ℕ,k+d.natAbs≤n ∧ normalWord l d k=T}

def normalLinear (l:ℝ)(d:ℤ): ℝ[X] →ₗ[ℝ] Ops:=
  (LinearMap.mulRight ℝ (pw (generator l) d)).comp (aeval ((generator l) h)).toLinearMap

theorem extend_normal_polynomial (l:ℝ)(n:ℕ)(d:ℤ)(p:ℝ[X])(bound:p.natDegree+d.natAbs≤n):
    np (generator l) d p∈normalFilt l n:=by
  have e:p=∑i∈p.support,p.coeff i • X^i:=by simpa only [Polynomial.smul_eq_C_mul] using p.as_sum_support_C_mul_X_pow
  change normalLinear l d p∈normalFilt l n
  rw [e,map_sum]
  apply Submodule.sum_mem _;intro k km
  rw [map_smul]
  apply Submodule.smul_mem _
  apply Submodule.subset_span;use d,k
  exact ⟨by have:=le_natDegree_of_mem_supp k km;omega,rfl⟩

def stringWord (d:ℤ)(k:ℕ):List Letter:=
  List.replicate k .h ++ match d with
    | .ofNat j=>List.replicate j .f
    | .negSucc j=>List.replicate (j+1) .e

theorem string_length (d:ℤ)(k:ℕ):(stringWord d k).length=k+d.natAbs:=by
  cases d <;>simp [stringWord]

theorem string_realizes_normal (l:ℝ)(d:ℤ)(k:ℕ):
    ((stringWord d k).map (generator l)).prod=normalWord l d k:=by
  cases d <;>simp [stringWord,normalWord,np,pw]

theorem true_filtered_normal_form (l:ℝ)(n:ℕ):filtered l n=normalFilt l n:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    obtain ⟨d,p,eq,_,len⟩:=sharp_word_normal l w
    rw [eq];exact extend_normal_polynomial l n d p (len.trans_le wl)
  · apply Submodule.span_le.mpr
    rintro _ ⟨d,k,le,rfl⟩
    apply Submodule.subset_span;use stringWord d k
    exact ⟨by rwa [string_length],string_realizes_normal l d k⟩

#print axioms sharp_word_normal
#print axioms true_filtered_normal_form
end AdS4CFT3.M2HiggsRankTwoPBW

