import AdS4CFT3.D4FluxActualBargmannDisjointRowCommutation

/-! # Exact true finite-N commutator of a mixed trace and its adjoint

The actual mixed trace raising/derivative lowering pair has
no off-color commutator terms: those operators genuinely
commute on disjoint rows. On one row the coefficient of the
commutator is the difference between the rising factorial
and the available falling factorial, with zero falling term
if the input occupation cannot support the entire removed row.
Summing colors gives an exact diagonal number-operator
commutator on the full polynomial model. This is not the
interacting full matrix ABJM operator commutator. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceCommutatorDiagonal
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row rowExponent rowMonomial trace)
open D4FluxActualBargmannMultiflavorTraceAdjoint (traceLowering rowLowering)
open D4FluxActualBargmannTraceLoweringCoefficients (rowFactor coefficient_row)
open D4FluxActualBargmannDisjointRowCommutation (row_creation_coeff different_color_commute)
variable {N:ℕ}
theorem row_sum {ι:Type*} (s:Finset ι) (i:Fin N) (r:Row) (F:ι→Polys N):
    rowLowering i r (∑j∈s,F j)=∑j∈s,rowLowering i r (F j):=by
  ext d
  rw [coefficient_row,coeff_sum,Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient_row]
def rowCommutator (i:Fin N) (r:Row) (F:Polys N):Polys N:=
  rowLowering i r (rowMonomial i r*F)-rowMonomial i r*rowLowering i r F
def traceCommutator (r:Row) (F:Polys N):Polys N:=
  traceLowering r (trace r*F)-trace r*traceLowering r F
theorem trace_commutator_sum (r:Row) (F:Polys N):
    traceCommutator r F=∑i:Fin N,rowCommutator i r F:=by
  unfold traceCommutator traceLowering trace
  rw [Finset.sum_mul]
  simp_rw [row_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun j i:Fin N=>rowMonomial j r*rowLowering i r F)]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rfl
  · intro j _ h
    rw [different_color_commute i j (Ne.symm h),sub_self]
  · simp
theorem row_annihilation_creation (i:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N):
    (rowLowering i r (rowMonomial i r*F)).coeff d=F.coeff d*(rowFactor d i r:ℂ):=by
  rw [coefficient_row,row_creation_coeff,if_pos (le_add_left le_rfl),(add_tsub_cancel_right d _)]
theorem row_creation_annihilation (i:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N):
    (rowMonomial i r*rowLowering i r F).coeff d=
      F.coeff d*(if rowExponent i r≤d then (rowFactor (d-rowExponent i r) i r:ℂ) else 0):=by
  classical
  rw [row_creation_coeff]
  by_cases H:rowExponent i r≤d
  · rw [if_pos H,if_pos H,coefficient_row,tsub_add_cancel_of_le H]
  · simp [H]
def rowNumber (d:ActualExponent N) (i:Fin N) (r:Row):ℂ:=
  (rowFactor d i r:ℂ)-(if rowExponent i r≤d then (rowFactor (d-rowExponent i r) i r:ℂ) else 0)
theorem row_commutator_diagonal (i:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N):
    (rowCommutator i r F).coeff d=F.coeff d*rowNumber d i r:=by
  rw [rowCommutator]
  rw [MvPolynomial.coeff_sub,row_annihilation_creation,row_creation_annihilation,rowNumber,mul_sub]
theorem actual_trace_commutator_diagonal (r:Row) (F:Polys N) (d:ActualExponent N):
    (traceCommutator r F).coeff d=F.coeff d*(∑i:Fin N,rowNumber d i r):=by
  rw [trace_commutator_sum,coeff_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>row_commutator_diagonal i r F d)
theorem trace_commutator_monomial_eigen (r:Row) (d:ActualExponent N) (a:ℂ):
    traceCommutator r (monomial d a)=(∑i:Fin N,rowNumber d i r) • monomial d a:=by
  ext e
  rw [actual_trace_commutator_diagonal,MvPolynomial.coeff_smul,coeff_monomial,smul_eq_mul]
  by_cases H:e=d
  · subst e;simp [mul_comm]
  · simp [H,Ne.symm H]
end AdS4CFT3.D4FluxActualBargmannTraceCommutatorDiagonal
#print axioms AdS4CFT3.D4FluxActualBargmannTraceCommutatorDiagonal.trace_commutator_monomial_eigen
