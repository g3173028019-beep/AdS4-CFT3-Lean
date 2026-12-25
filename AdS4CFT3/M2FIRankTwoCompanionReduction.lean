import AdS4CFT3.M2RankTwoGaugeWordContraction
import AdS4CFT3.M2RankTwoHolomorphicStateCount
import AdS4CFT3.M2FIRankTwoLiteralTraceRadical
/-! # Every closed Wick trace packet is an exact rank-two trace polynomial
A polynomial cyclic-vector intertwiner reduces the generic matrix to its
companion matrix; its determinant is cancelled in the coordinate domain,
never divided out at a field configuration. Thus the identity also holds
on scalar matrices, Jordan blocks, and all eigenvalue collisions. In the
companion contraction the numbers of 0→1 and 1→0 edges agree, which
directly gives a homogeneous polynomial in Tr A and det A. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow M2RankTwoHolomorphicTrace M2GaugeClosedTrace

def originalLetter:ColorMatrix MatrixPoly:=fun i j=>X (i,j)
def traceVar:MatrixPoly:=X (false,false)+X (true,true)
def detVar:MatrixPoly:=X (false,false)*X (true,true)-X (false,true)*X (true,false)
def companionLetter:ColorMatrix MatrixPoly
  | false,false=>0
  | false,true=> -detVar
  | true,false=>1
  | true,true=>traceVar

def cyclicChange:ColorMatrix MatrixPoly
  | false,false=>1
  | false,true=>X (false,false)
  | true,false=>0
  | true,true=>X (true,false)
def reverseChange:ColorMatrix MatrixPoly
  | false,false=>X (true,false)
  | false,true=> -X (false,false)
  | true,false=>0
  | true,true=>1

theorem companion_intertwines:originalLetter*cyclicChange=cyclicChange*companionLetter:=by
  apply Matrix.ext;intro i j;cases i <;>cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_bool,cyclicChange,originalLetter,companionLetter,traceVar,detVar] <;>ring

theorem change_scales:cyclicChange*reverseChange=(X (true,false):MatrixPoly) • (1:ColorMatrix MatrixPoly) ∧
    reverseChange*cyclicChange=(X (true,false):MatrixPoly) • (1:ColorMatrix MatrixPoly):=by
  constructor <;>apply Matrix.ext <;>intro i j <;>cases i <;>cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_bool,cyclicChange,reverseChange,Matrix.one_apply] <;>ring

theorem tensor_is_literal {n:ℕ}(s:TraceType n):tensor s originalLetter=literalTrace s:=by
  unfold tensor literalTrace
  apply Finset.sum_congr (by ext; simp);intro x _
  apply Finset.prod_congr rfl;intro i _;rfl

theorem literal_companion {n:ℕ}(s:TraceType n):literalTrace s=tensor s companionLetter:=by
  rw [←tensor_is_literal]
  have scaled:=cancel_intertwiner s originalLetter companionLetter cyclicChange reverseChange
    (X (true,false):MatrixPoly) companion_intertwines change_scales.1 change_scales.2
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) scaled

theorem companion_trace_entries:genericMatrix.trace=traceVar ∧ genericMatrix.det=detVar:=by
  simp [genericMatrix,Matrix.trace,Matrix.det_fin_two,Fin.sum_univ_two,traceVar,detVar]

theorem inventory_fills_degree {n:ℕ}(s:TraceType n)(x:Word n):
    flow s x false false+flow s x false true+flow s x true false+flow s x true true=n:=by
  have each(i:Fin n):flag (x i=false∧x (s i)=false)+flag (x i=false∧x (s i)=true)+
      flag (x i=true∧x (s i)=false)+flag (x i=true∧x (s i)=true)=1:=by
    cases h:x i <;>cases k:x (s i) <;>simp [h,k,flag]
  unfold flow;rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  simp_rw [each];simp

theorem genuine_companion_monomial {n:ℕ}(s:TraceType n)(x:Word n):
    (∏i:Fin n,companionLetter (x i) (x (s i)))=
      0^(flow s x false false)*(-detVar)^(flow s x false true)*traceVar^(flow s x true true):=by
  let e:=leftEdge s x
  have gathered:=Finset.prod_fiberwise' (univ:Finset (Fin n)) e
    (fun k:EdgeColor=>companionLetter k.1 k.2)
  have census(a b:Bool):(univ.filter (fun i:Fin n=>e i=(a,b))).card=flow s x a b:=
    (Fintype.card_subtype _).symm.trans (inventory_flow s x a b)
  change (∏i:Fin n,companionLetter (e i).1 (e i).2)=_
  rw [←gathered]
  simp only [Finset.prod_const,Fintype.prod_prod_type,Fintype.prod_bool,census,companionLetter,one_pow]
  ring

theorem each_trace_resolves {n:ℕ}(s:TraceType n):
    literalTrace s∈traceGrade genericMatrix n:=by
  rw [exact_trace_grade,literal_companion];unfold tensor
  apply (resolvedGrade genericMatrix n).sum_mem;intro x _
  rw [genuine_companion_monomial]
  by_cases nozero:flow s x false false=0
  · rw [nozero,pow_zero,one_mul]
    let r:=flow s x true true
    let m:=flow s x false true
    have d:r+2*m=n:=by
      have h:=inventory_fills_degree s x
      rw [nozero,color_conservation] at h;dsimp [r,m];omega
    have generator:=resolved_admitted genericMatrix r m
    rw [d] at generator
    have signed:((-1:ℂ)^m) • resolved genericMatrix r m∈resolvedGrade genericMatrix n:=
      (resolvedGrade genericMatrix n).smul_mem _ generator
    have eq:(-detVar)^m*traceVar^r=((-1:ℂ)^m) • resolved genericMatrix r m:=by
      simp only [resolved,companion_trace_entries.1,companion_trace_entries.2,Algebra.smul_def,
        map_pow,map_neg,map_one]
      rw [show -detVar=(-1)*detVar by ring,mul_pow];ring
    change (-detVar)^m*traceVar^r∈_
    rwa [eq]
  · simp only [zero_pow nozero,zero_mul];exact (resolvedGrade genericMatrix n).zero_mem

#print axioms literal_companion
#print axioms each_trace_resolves
end AdS4CFT3.M2FIRankTwo
