import AdS4CFT3.M2FIRankTwoCompanionReduction
import AdS4CFT3.M2RankTwoTraceBlockProduct
import AdS4CFT3.M2FIRankTwoCenterStress
/-! # Counting independently measurable finite-N closed trace packets
At every degree n the real-FI Gram form has precisely floor(n/2)+1
states after quotienting its radical. Representatives are the ordinary
trace/determinant monomials. Surjectivity is checked with actual one-
and two-slot contractions and disjoint multiplication; no assumption
that the exponentially overcomplete permutation labels are independent. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow M2RankTwoHolomorphicTrace M2GaugeClosedTrace
def slotSpan (n:ℕ):Submodule ℂ MatrixPoly:=Submodule.span ℂ (Set.range (literalTrace (n:=n)))

theorem slot_admitted {n:ℕ}(s:TraceType n):literalTrace s∈slotSpan n:=Submodule.subset_span ⟨s,rfl⟩
theorem scalar_slot : (1:MatrixPoly)∈slotSpan 0:=by
  simpa [literalTrace] using slot_admitted (1:TraceType 0)

def oneColors:Word 1≃Bool where
  toFun x:=x 0
  invFun b:=fun _=>b
  left_inv x:=by funext i;fin_cases i;rfl
  right_inv _:=rfl
def twoColors:Word 2≃Bool×Bool where
  toFun x:=(x 0,x 1)
  invFun v:=![v.1,v.2]
  left_inv x:=by funext i;fin_cases i <;>rfl
  right_inv _:=rfl

theorem single_realizes_trace:literalTrace (1:TraceType 1)=genericMatrix.trace:=by
  rw [companion_trace_entries.1]
  have eq:literalTrace (1:TraceType 1)=∑x:Word 1,(X (x 0,x 0):MatrixPoly):=by
    simp [literalTrace,leftEdge,Fin.prod_univ_one]
  rw [eq,show (∑x:Word 1,(X (x 0,x 0):MatrixPoly))=∑b:Bool,(X (b,b):MatrixPoly) from
    Equiv.sum_comp oneColors (fun b=>(X (b,b):MatrixPoly)),Fintype.sum_bool,traceVar]
  ring

theorem transposition_realizes_second:literalTrace doubleCycle=genericMatrix.trace^2-2*genericMatrix.det:=by
  have eq:literalTrace doubleCycle=∑x:Word 2,(X (x 0,x 1):MatrixPoly)*X (x 1,x 0):=by
    simp [literalTrace,leftEdge,doubleCycle,Fin.prod_univ_two]
  let f(v:Bool×Bool):MatrixPoly:=X (v.1,v.2)*X (v.2,v.1)
  change literalTrace doubleCycle=_
  rw [eq,show (∑x:Word 2,(X (x 0,x 1):MatrixPoly)*X (x 1,x 0))=∑v:Bool×Bool,f v from
    Equiv.sum_comp twoColors f,Fintype.sum_prod_type,companion_trace_entries.1,companion_trace_entries.2]
  simp [f,Fintype.sum_bool,traceVar,detVar];ring

theorem slots_multiply {a b:ℕ}{x y:MatrixPoly}(hx:x∈slotSpan a)(hy:y∈slotSpan b):x*y∈slotSpan (a+b):=by
  apply bilinear_from_generators (S:=Set.range (literalTrace (n:=a))) (T:=Set.range (literalTrace (n:=b))) _ hx hy
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  rw [←tensor_is_literal s,←tensor_is_literal t,←brane_product,tensor_is_literal];exact slot_admitted _

theorem elementary_slots:genericMatrix.trace∈slotSpan 1 ∧ genericMatrix.det∈slotSpan 2:=by
  have first:genericMatrix.trace∈slotSpan 1:=by rw [←single_realizes_trace];exact slot_admitted _
  refine ⟨first,?_⟩
  have a:=slots_multiply first first
  have b:=slot_admitted doubleCycle
  rw [transposition_realizes_second] at b
  have e:(1/2:ℂ) • (genericMatrix.trace*genericMatrix.trace-(genericMatrix.trace^2-2*genericMatrix.det))=
      genericMatrix.det:=by
    rw [Algebra.smul_def]
    change C (1/2:ℂ)*_=_
    rw [show genericMatrix.trace*genericMatrix.trace-(genericMatrix.trace^2-2*genericMatrix.det)=
      C (2:ℂ)*genericMatrix.det by rw [show (C (2:ℂ):MatrixPoly)=2 from C_eq_natCast 2];ring,←mul_assoc,←map_mul];norm_num
  rw [←e];exact (slotSpan 2).smul_mem _ ((slotSpan 2).sub_mem a b)

theorem slot_power {d:ℕ}{p:MatrixPoly}(hp:p∈slotSpan d)(k:ℕ):p^k∈slotSpan (k*d):=by
  induction k with
  | zero=>simpa using scalar_slot
  | succ k ih=>rw [pow_succ,Nat.succ_mul];exact slots_multiply ih hp

theorem all_closed_operators (n:ℕ):slotSpan n=traceGrade genericMatrix n:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩;exact each_trace_resolves s
  · rw [exact_trace_grade,resolved_is_basis_span]
    apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩
    have h:=slots_multiply (slot_power elementary_slots.1 (n-2*j.val)) (slot_power elementary_slots.2 j.val)
    have d:(n-2*j.val)*1+j.val*2=n:=by have small:=j.isLt;omega
    rw [d] at h;exact h

def physicalOperatorMap (n:ℕ):(TraceType n→ℂ)→ₗ[ℂ] MatrixPoly where
  toFun:=literalOperator
  map_add' a b:=by simp [literalOperator,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z a:=by simp [literalOperator,Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem measured_range (n:ℕ):LinearMap.range (physicalOperatorMap n)=slotSpan n:=by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩;exact (slotSpan n).sum_mem (fun s _=>(slotSpan n).smul_mem _ (slot_admitted s))
  · apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩
    refine ⟨fun t=>if t=s then 1 else 0,?_⟩
    change (∑t:TraceType n,(if t=s then (1:ℂ) else 0) • literalTrace t)=_
    simp [ite_smul]

/-- The radical definition is made with the *actual* normalized integral. -/
theorem true_FI_null_space (n:ℕ)(ζ:ℝ):
    {a:TraceType n→ℂ|pairing a a ζ=0}=(LinearMap.ker (physicalOperatorMap n):Set (TraceType n→ℂ)):=by
  ext a;exact physical_null_iff_matrix_identity a ζ

theorem positive_state_count (n:ℕ):Module.finrank ℂ ((TraceType n→ℂ)⧸LinearMap.ker (physicalOperatorMap n))=
    n/2+1:=by
  rw [LinearEquiv.finrank_eq (physicalOperatorMap n).quotKerEquivRange,measured_range,all_closed_operators,
    exact_holomorphic_dimension]

#print axioms all_closed_operators
#print axioms true_FI_null_space
#print axioms positive_state_count
end AdS4CFT3.M2FIRankTwo
