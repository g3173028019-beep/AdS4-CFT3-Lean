import AdS4CFT3.M2HiggsRankTwoGradedRows
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Actual associated-graded layers of the rank-two protected algebra
Every leading channel has an accessible physical operator, and the
kernel on words of length ≤n is exactly the shorter word span. Hence
real grade n has dimension 2n+1 at all central parameters, including
the physically selected spherical value. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open Finset MesonShiftTrace
def rebuild (l:ℝ)(n:ℕ):(Fin (2*n+1)→ℝ)→ₗ[ℝ]Ops where
  toFun v:=∑r:Fin (2*n+1),(v r/rowScale n r) • rowWord l n r
  map_add' v w:=by simp only [Pi.add_apply,add_div,add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply,mul_div_assoc]

theorem rebuild_value (l:ℝ)(n:ℕ)(v:Fin (2*n+1)→ℝ):
    rebuild l n v=∑r:Fin (2*n+1),(v r/rowScale n r) • rowWord l n r:=rfl

theorem rows_recover_data (l:ℝ)(n:ℕ)(v:Fin (2*n+1)→ℝ):
    layer n (rebuild l n v)=v:=by
  funext s;rw [rebuild_value,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,exact_row_readout]
  rw [Finset.sum_eq_single s]
  · simp [row_scale_nonzero]
  · intro j _ ne;simp [Ne.symm ne]
  · simp

theorem reconstructs_row (l:ℝ)(n:ℕ)(s:Fin (2*n+1)):
    rebuild l n (layer n (rowWord l n s))=rowWord l n s:=by
  rw [rebuild_value,Finset.sum_eq_single s]
  · rw [exact_row_readout,if_pos rfl,div_self (row_scale_nonzero _ _),one_smul]
  · intro j _ ne;rw [exact_row_readout,if_neg ne,zero_div,zero_smul]
  · simp

theorem reconstructed_is_observable (l:ℝ)(n:ℕ)(v:Fin (2*n+1)→ℝ):rebuild l n v∈filtered l n:=by
  rw [rebuild_value]
  exact Submodule.sum_mem _ (fun r _=>(filtered l n).smul_mem _ (actual_row_at_level l n r))

theorem shorter_is_lower (l:ℝ)(n:ℕ):strictlyFiltered l n ≤ filtered l n:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,h,rfl⟩;exact Submodule.subset_span ⟨w,h.le,rfl⟩

theorem lower_is_killed (l:ℝ)(n:ℕ):strictlyFiltered l n ≤ LinearMap.ker (layer n):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,lt,rfl⟩;exact strictly_shorter_vanishes n l w lt

def removeLeading (l:ℝ)(n:ℕ):Ops→ₗ[ℝ]Ops:=LinearMap.id-(rebuild l n).comp (layer n)

theorem remaining_is_shorter (l:ℝ)(n:ℕ){T:Ops}(mem:T∈filtered l n):
    T-rebuild l n (layer n T)∈strictlyFiltered l n:=by
  have incl:normalFilt l n ≤ (strictlyFiltered l n).comap (removeLeading l n):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,k,le,rfl⟩
    change normalWord l d k-rebuild l n (layer n (normalWord l d k))∈strictlyFiltered l n
    by_cases tight:k+d.natAbs=n
    · let s:=stringRow d k n tight
      have ids:=string_key d k n tight
      have key:rowWord l n s=normalWord l d k:=by unfold rowWord;dsimp only [s];rw [ids.1,ids.2]
      rw [←key,reconstructs_row,sub_self];exact Submodule.zero_mem _
    · have low:normalWord l d k∈strictlyFiltered l n:=by
        apply Submodule.subset_span;use stringWord d k
        exact ⟨by rw [string_length];omega,string_realizes_normal l d k⟩
      have z:layer n (normalWord l d k)=0:=lower_is_killed l n low
      rw [z,map_zero,sub_zero];exact low
  exact incl ((true_filtered_normal_form l n) ▸ mem)

def intrinsicLayer (l:ℝ)(n:ℕ):filtered l n→ₗ[ℝ](Fin (2*n+1)→ℝ):=
  (layer n).comp (filtered l n).subtype

def shorterInLayer (l:ℝ)(n:ℕ):Submodule ℝ (filtered l n):=
  (strictlyFiltered l n).comap (filtered l n).subtype

theorem intrinsic_kernel (l:ℝ)(n:ℕ):LinearMap.ker (intrinsicLayer l n)=shorterInLayer l n:=by
  ext T;change layer n T.val=0 ↔ T.val∈strictlyFiltered l n
  constructor
  · intro z;have low:=remaining_is_shorter l n T.property
    simpa only [z,map_zero,sub_zero] using low
  · exact fun mem=>lower_is_killed l n mem

theorem intrinsic_onto (l:ℝ)(n:ℕ):Function.Surjective (intrinsicLayer l n):=by
  intro v;exact ⟨⟨rebuild l n v,reconstructed_is_observable l n v⟩,rows_recover_data l n v⟩

/-- Two measured operators are the same class iff their difference
comes from genuinely shorter physical words. -/
theorem same_row_iff_shorter (l:ℝ)(n:ℕ)(A B:filtered l n):
    intrinsicLayer l n A=intrinsicLayer l n B ↔ A.val-B.val∈strictlyFiltered l n:=by
  change _ ↔ A-B∈shorterInLayer l n
  rw [←intrinsic_kernel,LinearMap.mem_ker]
  change layer n A.val=layer n B.val ↔ layer n (A.val-B.val)=0
  rw [map_sub,sub_eq_zero]

def physicalCosets (l:ℝ)(n:ℕ):Setoid (filtered l n):=Setoid.ker (intrinsicLayer l n)

def readClass (l:ℝ)(n:ℕ):Quotient (physicalCosets l n)→(Fin (2*n+1)→ℝ):=
  Quotient.lift (intrinsicLayer l n) (fun _ _ e=>e)

theorem physical_coset_condition (l:ℝ)(n:ℕ)(A B:filtered l n):
    (Quotient.mk (physicalCosets l n) A=Quotient.mk (physicalCosets l n) B) ↔
      A.val-B.val∈strictlyFiltered l n:=
  Quotient.eq.trans (same_row_iff_shorter l n A B)

def exact_graded_classes (l:ℝ)(n:ℕ):
    Quotient (physicalCosets l n)≃(Fin (2*n+1)→ℝ) where
  toFun:=readClass l n
  invFun v:=Quotient.mk _ ⟨rebuild l n v,reconstructed_is_observable l n v⟩
  left_inv:=by
    intro q;induction q using Quotient.inductionOn with
    | _ a=>apply Quotient.sound;exact rows_recover_data _ _ _
  right_inv:=rows_recover_data l n

/-- The induced vector space is the actual image of the observable
linear map. The coset equivalence above and additivity/scalar
linearity identify its elements, without quotient-instance ambiguity. -/
abbrev physicalGradedSpace (l:ℝ)(n:ℕ):=LinearMap.range (intrinsicLayer l n)

theorem protected_layer_dimension (l:ℝ)(n:ℕ):
    Module.finrank ℝ (physicalGradedSpace l n)=2*n+1:=by
  rw [physicalGradedSpace,LinearMap.range_eq_top.mpr (intrinsic_onto l n),finrank_top,Module.finrank_pi,Fintype.card_fin]

#print axioms intrinsic_kernel
#print axioms protected_layer_dimension
end AdS4CFT3.M2HiggsRankTwoPBW

