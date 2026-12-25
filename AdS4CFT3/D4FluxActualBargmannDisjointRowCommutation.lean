import AdS4CFT3.D4FluxActualBargmannTraceLoweringCoefficients

/-! # True mixed row creation and lowering commute on different colors

Different diagonal branes occupy genuinely disjoint Cartesian
slots. Adding a monomial row at j cannot change the
differentiation coefficient or removal support of an i-row
derivative for i≠j. The exact Cartesian coefficient formula
therefore proves the operators commute even on completely
general polynomial states, including repeated rows.
This is not an assumption about non-diagonal matrix dynamics. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannDisjointRowCommutation
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row rowExponent rowExponent_entry rowMonomial)
open D4FluxActualBargmannMultiflavorTraceAdjoint (rowLowering)
open D4FluxActualBargmannTraceLoweringCoefficients (rowFactor coefficient_row)
variable {N:ℕ}
theorem row_creation_coeff (j:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N):
    (rowMonomial j r*F).coeff d=
      if rowExponent j r≤d then F.coeff (d-rowExponent j r) else 0:=by
  classical
  rw [rowMonomial,coeff_monomial_mul']
  simp
theorem other_row_le (i j:Fin N) (h:i≠j) (r s:Row) (d:ActualExponent N):
    rowExponent j r≤d+rowExponent i s↔rowExponent j r≤d:=by
  constructor
  · intro H x
    rcases x with ⟨a,b⟩
    have E:=H (a,b)
    by_cases Z:j=a
    · subst a
      simpa [rowExponent_entry,Finsupp.add_apply,h] using E
    · simp [rowExponent_entry,Z]
  · exact fun H=>H.trans le_self_add
theorem other_row_shift (i j:Fin N) (h:i≠j) (r s:Row) (d:ActualExponent N):
    d+rowExponent i s-rowExponent j r=(d-rowExponent j r)+rowExponent i s:=by
  ext x
  rcases x with ⟨a,b⟩
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,rowExponent_entry]
  by_cases Z:j=a
  · subst a;simp [h]
  · simp [Z]
theorem other_row_factor (i j:Fin N) (h:i≠j) (r s:Row) (d:ActualExponent N):
    rowFactor (d-rowExponent j r) i s=rowFactor d i s:=by
  simp [rowFactor,Finsupp.tsub_apply,rowExponent_entry,Ne.symm h]
theorem different_color_commute (i j:Fin N) (h:i≠j) (r s:Row) (F:Polys N):
    rowLowering i s (rowMonomial j r*F)=rowMonomial j r*rowLowering i s F:=by
  ext d
  rw [coefficient_row,row_creation_coeff,row_creation_coeff]
  by_cases H:rowExponent j r≤d
  · rw [if_pos ((other_row_le i j h r s d).mpr H),if_pos H,other_row_shift i j h,coefficient_row,other_row_factor i j h]
  · rw [if_neg (fun E=>H ((other_row_le i j h r s d).mp E)),if_neg H,zero_mul]
end AdS4CFT3.D4FluxActualBargmannDisjointRowCommutation
#print axioms AdS4CFT3.D4FluxActualBargmannDisjointRowCommutation.different_color_commute
