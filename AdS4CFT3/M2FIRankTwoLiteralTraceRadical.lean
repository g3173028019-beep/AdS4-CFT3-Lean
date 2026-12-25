import AdS4CFT3.M2FIRankTwoPhysicalGram
import Mathlib.Algebra.MvPolynomial.Coeff
/-! # The null space is precisely the actual rank-two matrix trace identities
The holomorphic insertions here are polynomials in the entries of one
unconstrained complex 2×2 matrix at a null polarization. Slot cycles
encode traces and products of traces; there is no assumption that
partitions label independent states. The real-FI two-point metric
vanishes exactly when that ordinary matrix polynomial vanishes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow
variable {n:ℕ}
abbrev MatrixPoly:=MvPolynomial EdgeColor ℂ

def encoding (u:Kind n):EdgeColor→₀ℕ:=Finsupp.indicator univ (fun k _=>(u k).val)

theorem encoding_injective :Function.Injective (encoding (n:=n)):=by
  intro u v e;funext k;apply Fin.ext
  simpa [encoding] using congrArg (fun f:EdgeColor→₀ℕ=>f k) e

/-- Explicit color contraction ∏cycles Tr(A^length) with each index
summed over both true colors. Entries are independent commuting fields
at the chosen null polarization. -/
def literalTrace (s:TraceType n):MatrixPoly:=∑x:Word n,∏i:Fin n,X (leftEdge s x i)
def literalOperator (a:TraceType n→ℂ):MatrixPoly:=∑s:TraceType n,a s • literalTrace s

theorem colored_monomial (s:TraceType n)(x:Word n):
    (∏i:Fin n,X (leftEdge s x i):MatrixPoly)=monomial (encoding (kind s x)) 1:=by
  rw [←Finset.prod_fiberwise' (univ:Finset (Fin n)) (leftEdge s x) (fun k=>(X k:MatrixPoly))]
  simp only [Finset.prod_const]
  have e(k:EdgeColor):(univ.filter (fun i:Fin n=>leftEdge s x i=k)).card=((kind s x) k).val:=
    (Fintype.card_subtype _).symm
  simp_rw [e];exact prod_X_pow _ _

theorem trace_inventory_expansion (s:TraceType n):
    literalTrace s=∑u:Kind n,(traceCoefficient s u:ℂ) • monomial (encoding u) (1:ℂ):=by
  unfold literalTrace;simp_rw [colored_monomial]
  rw [sum_by_kind s (fun u=>monomial (encoding u) (1:ℂ))]
  simp only [Nat.cast_smul_eq_nsmul]

theorem actual_polynomial_expansion (a:TraceType n→ℂ):
    literalOperator a=∑u:Kind n,coefficientVector a u • monomial (encoding u) (1:ℂ):=by
  unfold literalOperator coefficientVector
  simp_rw [trace_inventory_expansion,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

theorem measured_matrix_coefficient (a:TraceType n→ℂ)(u:Kind n):
    (literalOperator a).coeff (encoding u)=coefficientVector a u:=by
  rw [actual_polynomial_expansion,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single u]
  · simp [MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial]
  · intro v _ ne;rw [MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial]
    simp [ne,Ne.symm ne,encoding_injective.eq_iff]
  · simp

theorem actual_trace_identities (a:TraceType n→ℂ):
    literalOperator a=0 ↔ ∀u:Kind n,coefficientVector a u=0:=by
  constructor
  · intro e u;rw [←measured_matrix_coefficient,e];simp
  · intro h;rw [actual_polynomial_expansion];simp [h]

theorem physical_null_iff_matrix_identity (a:TraceType n→ℂ)(ζ:ℝ):
    pairing a a ζ=0 ↔ literalOperator a=0:=(exact_physical_radical a ζ).trans (actual_trace_identities a).symm

theorem strict_metric_on_measurable_operator (a:TraceType n→ℂ)(ζ:ℝ)(h:literalOperator a≠0):
    0<(pairing a a ζ).re:=by
  apply nonzero_state_positive
  by_contra! allzero;exact h ((actual_trace_identities a).mpr allzero)

#print axioms physical_null_iff_matrix_identity
#print axioms strict_metric_on_measurable_operator
end AdS4CFT3.M2FIRankTwo
