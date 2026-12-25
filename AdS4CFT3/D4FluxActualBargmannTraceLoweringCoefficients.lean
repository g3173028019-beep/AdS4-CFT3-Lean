import AdS4CFT3.D4FluxActualBargmannTraceLoweringPhysical

/-! # Closed physical differential matrix of mixed trace lowering

Every output Cartesian coefficient of the actual mixed trace
adjoint is a finite sum of input coefficients shifted upward
by one full row, weighted by the four exact rising factorials.
This is the genuine finite-rank action on arbitrary physical
polynomials, including overlapping occupations and repeated
rows; no dilute large-N approximation is made. The derivative
also lowers the actual matter grade by exactly the letter's
weight, not merely the discrete phase residue. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceLoweringCoefficients
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row row weight rowExponent rowExponent_entry)
open D4FluxActualBargmannMultiflavorTraceAdjoint (loweringPower rowLowering traceLowering)
open D4FluxActualBargmannTraceLoweringPhysical (trace_support)
variable {N:ℕ}
theorem coefficient_power (i:Slot N) (n:ℕ) (F:Polys N) (d:ActualExponent N):
    (loweringPower i n F).coeff d=F.coeff (d+Finsupp.single i n)*(((d i+1).ascFactorial n):ℂ):=by
  induction n generalizing F with
  | zero=>simp [loweringPower]
  | succ n IH=>
    change (loweringPower i n (pderiv i F)).coeff d=_
    rw [IH,coeff_pderiv,add_assoc,←Finsupp.single_add,Nat.ascFactorial_succ]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
def rowFactor (d:ActualExponent N) (i:Fin N) (r:Row):ℕ:=
  ∏a:Fin 4,(d (i,a)+1).ascFactorial (r a)
theorem coefficient_row (i:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N):
    (rowLowering i r F).coeff d=F.coeff (d+rowExponent i r)*(rowFactor d i r:ℂ):=by
  unfold rowLowering rowFactor
  simp_rw [coefficient_power]
  rw [rowExponent,Fin.sum_univ_four,Fin.prod_univ_four]
  have E:d+Finsupp.single (i,3) (r 3)+Finsupp.single (i,2) (r 2)+Finsupp.single (i,1) (r 1)+
      Finsupp.single (i,0) (r 0)=d+(Finsupp.single (i,0) (r 0)+Finsupp.single (i,1) (r 1)+
      Finsupp.single (i,2) (r 2)+Finsupp.single (i,3) (r 3)):=by abel
  rw [E]
  simp only [Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq,true_and,Nat.cast_mul]
  norm_num
  ring
theorem exact_lowering_coefficients (r:Row) (F:Polys N) (d:ActualExponent N):
    (traceLowering r F).coeff d=
      ∑i:Fin N,F.coeff (d+rowExponent i r)*(rowFactor d i r:ℂ):=by
  simp [traceLowering,coeff_sum,coefficient_row]
theorem row_degree (i:Fin N) (r:Row):
    (rowExponent i r).degree=weight r:=by
  rw [rowExponent,map_sum,weight]
  simp [Finsupp.degree_single]
theorem actual_degree_lowering (r:Row) {n:ℕ} (F:Polys N)
    (h:F.IsHomogeneous n):
      (traceLowering r F).IsHomogeneous (n-weight r):=by
  intro d hd
  obtain ⟨i,hi⟩:=trace_support r F d (mem_support_iff.mpr hd)
  have E:=h (mem_support_iff.mp hi)
  have J:(d+rowExponent i r).degree=n:=by rw [Finsupp.degree_eq_weight_one];exact E
  rw [map_add,row_degree] at J
  have D:d.degree=n-weight r:=by omega
  rw [Finsupp.degree_eq_weight_one] at D
  exact D
theorem annihilate_below_grade (r:Row) {n:ℕ} (F:Polys N)
    (hf:F.IsHomogeneous n) (h:n<weight r):traceLowering r F=0:=by
  ext d
  change (traceLowering r F).coeff d=0
  by_contra Z
  obtain ⟨i,hi⟩:=trace_support r F d (mem_support_iff.mpr Z)
  have E:=hf (mem_support_iff.mp hi)
  have J:(d+rowExponent i r).degree=n:=by rw [Finsupp.degree_eq_weight_one];exact E
  rw [map_add,row_degree] at J
  omega
end AdS4CFT3.D4FluxActualBargmannTraceLoweringCoefficients
#print axioms AdS4CFT3.D4FluxActualBargmannTraceLoweringCoefficients.exact_lowering_coefficients
#print axioms AdS4CFT3.D4FluxActualBargmannTraceLoweringCoefficients.actual_degree_lowering
