import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # The finite-rank holomorphic trace states before FI averaging
For an actual rank-two matrix of commuting holomorphic fields, products
of power traces of total letter number n span exactly the degree-n
monomials in the trace and determinant. This is a homogeneous
Cayley-Hamilton consequence, not independence of multitraces labelled
by partitions. It remains valid at coincident eigenvalues and Jordan
blocks without diagonalizing the matrix. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2RankTwoHolomorphicTrace
open Finset Matrix
variable {R:Type*}[CommRing R][Algebra ℂ R]
abbrev Mat (R:Type*):=Matrix (Fin 2) (Fin 2) R
def powerTrace (A:Mat R)(n:ℕ):R:=Matrix.trace (A^n)
def traceWord (A:Mat R)(l:List ℕ):R:=(l.map (powerTrace A)).prod
def traceGrade (A:Mat R)(n:ℕ):Submodule ℂ R:=Submodule.span ℂ {v|∃l:List ℕ,l.sum=n ∧ traceWord A l=v}
def resolved (A:Mat R)(a b:ℕ):R:=A.trace^a*A.det^b
def resolvedGrade (A:Mat R)(n:ℕ):Submodule ℂ R:=Submodule.span ℂ {v|∃a b:ℕ,a+2*b=n ∧ resolved A a b=v}

theorem actual_rank_two_identity (A:Mat R):A^2=A.trace • A-A.det • (1:Mat R):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two,Matrix.one_apply] <;>ring

theorem trace_rank_recurrence (A:Mat R)(n:ℕ):
    powerTrace A (n+2)=A.trace*powerTrace A (n+1)-A.det*powerTrace A n:=by
  have e:A^(n+2)=A^2*A^n:=by rw [←pow_add];congr 1;omega
  rw [powerTrace,e,actual_rank_two_identity,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,←pow_succ']
  rfl

theorem reduced_det (A:Mat R):A.det=(1/2:ℂ) • (powerTrace A 1*powerTrace A 1-powerTrace A 2):=by
  have e:powerTrace A 1*powerTrace A 1-powerTrace A 2=(2:ℂ) • A.det:=by
    rw [two_smul]
    simp [powerTrace,pow_two,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    ring
  rw [e,smul_smul];norm_num

theorem bilinear_from_generators {S T:Set R}{V:Submodule ℂ R}
    (gen:∀x∈S,∀y∈T,x*y∈V){x y:R}(hx:x∈Submodule.span ℂ S)(hy:y∈Submodule.span ℂ T):x*y∈V:=by
  induction hx using Submodule.span_induction with
  | mem a ha=>
    induction hy using Submodule.span_induction with
    | mem b hb=>exact gen a ha b hb
    | zero=>rw [mul_zero];exact V.zero_mem
    | add q r _ _ hq hr=>rw [mul_add];exact V.add_mem hq hr
    | smul z q _ hq=>rw [mul_smul_comm];exact V.smul_mem z hq
  | zero=>rw [zero_mul];exact V.zero_mem
  | add p q _ _ hp hq=>rw [add_mul];exact V.add_mem hp hq
  | smul z p _ hp=>rw [smul_mul_assoc];exact V.smul_mem z hp

theorem word_admitted (A:Mat R)(l:List ℕ):traceWord A l∈traceGrade A l.sum:=
  Submodule.subset_span ⟨l,rfl,rfl⟩
theorem trace_admitted (A:Mat R)(a:ℕ):powerTrace A a∈traceGrade A a:=by
  simpa [traceWord] using word_admitted A [a]

theorem resolved_admitted (A:Mat R)(a b:ℕ):resolved A a b∈resolvedGrade A (a+2*b):=
  Submodule.subset_span ⟨a,b,rfl,rfl⟩

theorem trace_closed (A:Mat R){a b:ℕ}{x y:R}(hx:x∈traceGrade A a)(hy:y∈traceGrade A b):
    x*y∈traceGrade A (a+b):=by
  refine bilinear_from_generators (S:={v|∃l:List ℕ,l.sum=a∧traceWord A l=v})
    (T:={v|∃l:List ℕ,l.sum=b∧traceWord A l=v}) ?_ hx hy
  rintro _ ⟨l,rfl,rfl⟩ _ ⟨k,rfl,rfl⟩
  simpa [traceWord] using word_admitted A (l++k)

theorem resolved_closed (A:Mat R){a b:ℕ}{x y:R}(hx:x∈resolvedGrade A a)(hy:y∈resolvedGrade A b):
    x*y∈resolvedGrade A (a+b):=by
  refine bilinear_from_generators (S:={v|∃q r:ℕ,q+2*r=a∧resolved A q r=v})
    (T:={v|∃q r:ℕ,q+2*r=b∧resolved A q r=v}) ?_ hx hy
  rintro _ ⟨q,r,rfl,rfl⟩ _ ⟨s,t,rfl,rfl⟩
  have h:=resolved_admitted A (q+s) (r+t)
  rw [show q+s+2*(r+t)=(q+2*r)+(s+2*t) by omega] at h
  simpa only [resolved,pow_add,mul_mul_mul_comm] using h

theorem first_two_generators (A:Mat R):
    A.trace∈resolvedGrade A 1 ∧ A.det∈resolvedGrade A 2 ∧ (1:R)∈resolvedGrade A 0:=by
  exact ⟨by simpa [resolved] using resolved_admitted A 1 0,
    by simpa [resolved] using resolved_admitted A 0 1,by simpa [resolved] using resolved_admitted A 0 0⟩

theorem all_power_traces_resolve (A:Mat R)(n:ℕ):powerTrace A n∈resolvedGrade A n:=by
  obtain ⟨tr,det,unit⟩:=first_two_generators A
  induction n using Nat.twoStepInduction with
  | zero=>have h:=(resolvedGrade A 0).add_mem unit unit
          rw [show (1:R)+1=2 by norm_num] at h
          simpa [powerTrace,Matrix.trace,Fin.sum_univ_two] using h
  | one=>simpa [powerTrace] using tr
  | more n h₀ h₁=>
    rw [trace_rank_recurrence];apply (resolvedGrade A (n+2)).sub_mem
    · simpa only [show 1+(n+1)=n+2 by omega] using resolved_closed A tr h₁
    · simpa only [show 2+n=n+2 by omega] using resolved_closed A det h₀

theorem trace_grade_resolves (A:Mat R)(n:ℕ):traceGrade A n≤resolvedGrade A n:=by
  apply Submodule.span_le.mpr;rintro _ ⟨l,rfl,rfl⟩
  induction l with
  | nil=>exact (first_two_generators A).2.2
  | cons a l ih=>exact resolved_closed A (all_power_traces_resolve A a) ih

theorem determinant_measurable (A:Mat R):A.det∈traceGrade A 2:=by
  rw [reduced_det]
  exact (traceGrade A 2).smul_mem _ ((traceGrade A 2).sub_mem
    (trace_closed A (trace_admitted A 1) (trace_admitted A 1)) (trace_admitted A 2))

theorem powers_in_grade (A:Mat R){v:R}{d:ℕ}(h:v∈traceGrade A d)(k:ℕ):v^k∈traceGrade A (k*d):=by
  induction k with
  | zero=>simpa [traceWord] using word_admitted A []
  | succ k ih=>rw [pow_succ,Nat.succ_mul];exact trace_closed A ih h

/-- Equality of actual polynomials rather than a count inferred from
generic diagonal eigenvalue data. -/
theorem exact_trace_grade (A:Mat R)(n:ℕ):traceGrade A n=resolvedGrade A n:=by
  apply le_antisymm (trace_grade_resolves _ _)
  apply Submodule.span_le.mpr;rintro _ ⟨a,b,rfl,rfl⟩
  have t:A.trace∈traceGrade A 1:=by simpa [powerTrace] using trace_admitted A 1
  have g:=trace_closed A (powers_in_grade A t a) (powers_in_grade A (determinant_measurable A) b)
  change resolved A a b∈traceGrade A (a+2*b)
  simpa only [resolved,Nat.mul_one,Nat.mul_comm b 2] using g

#print axioms exact_trace_grade
end AdS4CFT3.M2RankTwoHolomorphicTrace
