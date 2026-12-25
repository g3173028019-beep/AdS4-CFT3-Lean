import AdS4CFT3.D4FluxActualBargmannCreationAdjoint
import AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion

/-! # Actual finite-rank mixed trace lowering differential operator

On the explicit independent diagonal oscillator measure,
the adjoint of a genuine mixed trace multiplication is the
sum of the genuine coordinate derivative words with precisely
the four occupation exponents on each brane. This is a true
finite-rank operator identity for arbitrary polynomial states,
not just separate monomial Gram matrix elements. The normalized
trace lowers with the same real normalization factor.
No full interacting quantum ABJM OPE is inferred. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannMultiflavorTraceAdjoint
open MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualMultiflavorResidualRing (Row rowExponent rowMonomial trace)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannGramLinearity (gram_sum_left gram_sum_right)
open D4FluxActualBargmannCreationAdjoint (actual_coordinate_adjoint)
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualBargmannNormalizedTraceFusion (normalizedTrace normalization normalization_conj)
open D4FluxActualNormalizedBargmannOrbitProducts (gram_scaled)
variable {N k:ℕ}
def loweringPower (i:Slot N) (n:ℕ) (F:Polys N):Polys N:=(pderiv i)^[n] F
theorem coordinate_power_adjoint (i:Slot N) (n:ℕ) (F G:Polys N):
    gram (X i^n*F) G=gram F (loweringPower i n G):=by
  induction n generalizing G with
  | zero=>simp [loweringPower]
  | succ n IH=>
    rw [pow_succ',mul_assoc,actual_coordinate_adjoint,IH,loweringPower,loweringPower,
      Function.iterate_succ_apply]
theorem row_product (i:Fin N) (r:Row):
    rowMonomial i r=(X (i,0))^(r 0)*(X (i,1))^(r 1)*(X (i,2))^(r 2)*(X (i,3))^(r 3):=by
  rw [rowMonomial,rowExponent,monomial_sum_index,C_1,one_mul]
  simp_rw [←X_pow_eq_monomial]
  rw [Fin.prod_univ_four]
def rowLowering (i:Fin N) (r:Row) (F:Polys N):Polys N:=
  loweringPower (i,3) (r 3) (loweringPower (i,2) (r 2)
    (loweringPower (i,1) (r 1) (loweringPower (i,0) (r 0) F)))
theorem row_adjoint (i:Fin N) (r:Row) (F G:Polys N):
    gram (rowMonomial i r*F) G=gram F (rowLowering i r G):=by
  rw [row_product]
  simp only [mul_assoc,coordinate_power_adjoint,rowLowering]
def traceLowering (r:Row) (F:Polys N):Polys N:=∑i:Fin N,rowLowering i r F
theorem actual_trace_adjoint (r:Row) (F G:Polys N):
    gram (trace r*F) G=gram F (traceLowering r G):=by
  rw [trace,Finset.sum_mul,gram_sum_left,traceLowering,gram_sum_right]
  exact Finset.sum_congr rfl (fun i _=>row_adjoint i r F G)
theorem actual_normalized_trace_adjoint (r:Letter k) (F G:Polys N):
    gram (normalizedTrace N r*F) G=gram F (normalization N r • traceLowering r.val G):=by
  rw [normalizedTrace,smul_mul_assoc]
  have E:=gram_scaled (normalization N r) 1 (trace r.val*F) G
  have J:=gram_scaled 1 (normalization N r) F (traceLowering r.val G)
  rw [one_smul,mul_one,normalization_conj] at E
  rw [one_smul,map_one,one_mul] at J
  rw [E,J,actual_trace_adjoint]
end AdS4CFT3.D4FluxActualBargmannMultiflavorTraceAdjoint
#print axioms AdS4CFT3.D4FluxActualBargmannMultiflavorTraceAdjoint.actual_trace_adjoint
#print axioms AdS4CFT3.D4FluxActualBargmannMultiflavorTraceAdjoint.actual_normalized_trace_adjoint
