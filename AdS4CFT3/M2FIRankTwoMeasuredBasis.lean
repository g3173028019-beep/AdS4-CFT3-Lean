import AdS4CFT3.M2FIRankTwoRelativeNorm
import AdS4CFT3.M2FIRankTwoSlotStateCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-! # An orthogonal, complete, measurable basis in the real-FI rank-two sector
Each class has a representative in the original finite slot space.
The free center occupation and traceless quadratic power give mutually
orthogonal vectors. The diagonal entries are explicit all-order gap
moments, and the finite state count proves that no protected
holomorphic trace class has been omitted. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow M2RankTwoHolomorphicTrace

theorem linear_mode_is_trace :linearMode 1=genericMatrix.trace:=by
  rw [companion_trace_entries.1];simp [linearMode,traceVar]

theorem subtract_free_trace :relativeField=(1/2:ℂ) •
    (genericMatrix.trace^2-(4:ℂ) • genericMatrix.det):=by
  rw [companion_trace_entries.1,companion_trace_entries.2]
  simp only [relativeField,linearMode,offDiagonal,Algebra.smul_def,MvPolynomial.algebraMap_eq,
    map_neg,map_one,neg_one_mul,traceVar,detVar,add_neg_cancel_left]
  have h:(2:MatrixPoly)*C (1/2:ℂ)=1:=by
    rw [←show (C (2:ℂ):MatrixPoly)=2 from MvPolynomial.C_eq_natCast 2,←map_mul];norm_num
  norm_num only [map_ofNat]
  linear_combination -2*(X (false,true):MatrixPoly)*X (true,false)*h

theorem relative_field_measurable :relativeField∈slotSpan 2:=by
  rw [subtract_free_trace,pow_two]
  have trSq:genericMatrix.trace*genericMatrix.trace∈slotSpan 2:=
    slots_multiply (a:=1) (b:=1) (x:=genericMatrix.trace) (y:=genericMatrix.trace) elementary_slots.1 elementary_slots.1
  exact (slotSpan 2).smul_mem _ ((slotSpan 2).sub_mem trSq ((slotSpan 2).smul_mem _ elementary_slots.2))

def orthogonalOperator (n:ℕ)(j:Block n):MatrixPoly:=separatedOperator (n-2*j.val) j.val

theorem orthogonal_measurable (n:ℕ)(j:Block n):orthogonalOperator n j∈slotSpan n:=by
  have u:linearMode 1∈slotSpan 1:=by rw [linear_mode_is_trace];exact elementary_slots.1
  have h:=slots_multiply (slot_power u (n-2*j.val)) (slot_power relative_field_measurable j.val)
  have d:(n-2*j.val)*1+j.val*2=n:=by have sm:=j.isLt;omega
  rw [d] at h;exact h

theorem actual_slot_representative (n:ℕ)(j:Block n):∃a:TraceType n→ℂ,literalOperator a=orthogonalOperator n j:=by
  have h:=orthogonal_measurable n j;rw [←measured_range] at h;exact h

def blockPacket (n:ℕ)(j:Block n):TraceType n→ℂ:=Classical.choose (actual_slot_representative n j)

theorem represents_block (n:ℕ)(j:Block n):literalOperator (blockPacket n j)=orthogonalOperator n j:=
  Classical.choose_spec (actual_slot_representative n j)

def oneColorProbe:MatrixPoly→ₐ[ℂ]ℂ:=MvPolynomial.aeval fun k=>if k=(false,false) then 1 else 0

theorem one_color_probe (s j:ℕ):oneColorProbe (separatedOperator s j)=(1/2:ℂ)^j:=by
  simp [oneColorProbe,separatedOperator,linearMode,relativeField,offDiagonal]

theorem block_nonzero (n:ℕ)(j:Block n):orthogonalOperator n j≠0:=by
  intro e;have v:=one_color_probe (n-2*j.val) j.val
  change oneColorProbe (orthogonalOperator n j)=_ at v
  rw [e,map_zero] at v;exact (pow_ne_zero _ (by norm_num : (1/2:ℂ)≠0)) v.symm

theorem off_diagonal_blocks {n:ℕ}(i j:Block n)(ne:i≠j)(ζ:ℝ):
    pairing (blockPacket n i) (blockPacket n j) ζ=0:=by
  apply actual_center_orthogonality ζ _ _ (n-2*i.val) i.val (n-2*j.val) j.val
    (represents_block n i) (represents_block n j)
  intro h;apply ne;apply Fin.ext;have i':=i.isLt;have j':=j.isLt;omega

theorem block_diagonal {n:ℕ}(j:Block n)(ζ:ℝ):
    pairing (blockPacket n j) (blockPacket n j) ζ=
      (2^(n-2*j.val)*((n-2*j.val).factorial:ℂ))*relativeSum j.val ζ/(2:ℂ)^n:=by
  rw [measured_fischer,represents_block,orthogonalOperator,real_separated,equal_center_sector,exact_relative_Wick_norm]

theorem block_positive {n:ℕ}(j:Block n)(ζ:ℝ):0<(pairing (blockPacket n j) (blockPacket n j) ζ).re:=by
  apply strict_metric_on_measurable_operator;rw [represents_block];exact block_nonzero n j

theorem literal_block_independence (n:ℕ):LinearIndependent ℂ (orthogonalOperator n):=by
  apply Fintype.linearIndependent_iff.mpr;intro q h j
  let read:=polynomialDual 0 (orthogonalOperator n j)
  have measurement:=congrArg read h
  rw [map_sum,map_zero,Finset.sum_eq_single j] at measurement
  · rw [map_smul,smul_eq_mul] at measurement
    apply (mul_eq_zero.mp measurement).resolve_right
    intro z
    have strong:=block_positive j 0
    rw [measured_fischer,represents_block,orthogonalOperator,real_separated] at strong
    change polynomialDual 0 (orthogonalOperator _ _) (orthogonalOperator _ _)=0 at z
    unfold orthogonalOperator at z;rw [z,zero_div] at strong;exact (lt_irrefl 0) strong
  · intro i _ ne;rw [map_smul]
    have vanish:read (orthogonalOperator n i)=0:=by
      apply center_sectors_orthogonal
      intro eq;apply ne;apply Fin.ext;have sm:=i.isLt;have sj:=j.isLt;omega
    rw [vanish,smul_zero]
  · simp

theorem entire_physical_orthogonal_basis (n:ℕ):
    Submodule.span ℂ (Set.range (orthogonalOperator n))=slotSpan n:=by
  letI :FiniteDimensional ℂ (slotSpan n):=FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩;exact orthogonal_measurable n j
  · rw [finrank_span_eq_card (literal_block_independence n),all_closed_operators,exact_holomorphic_dimension]
    exact Fintype.card_fin _

#print axioms entire_physical_orthogonal_basis
#print axioms block_diagonal
#print axioms block_positive
end AdS4CFT3.M2FIRankTwo
