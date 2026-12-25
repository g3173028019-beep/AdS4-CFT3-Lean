import AdS4CFT3.TwistedABJMActualSquareOrientationChoice
import AdS4CFT3.TwistedABJMRankThreeSquareActiveBudget
import AdS4CFT3.TwistedABJMPrincipalDoubletDistinctness
import AdS4CFT3.TwistedABJMPrincipalSquareExteriorConstraints
/-! # The actual isolated rank-three four-cycle realizes the normalized square chart
Given an actual directed square in a generic principal chamber,
the independent same-doublet flavor exchanges align its four
edge labels. Generic distinct fugacities ensure that the other
three letters on each internal edge are regular, and the
principal zero-pole separation prevents an overlapping opposite
divisor. With at most four active chiral vertices, all exterior
links are regular. Consequently every such isolated rank-three
collision realizes the explicit square boundary chart, rather
than merely satisfying a chosen model of a collision. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem square_flavor_regular_of_principal_distinct {θ:Angles}(P:principalAngles θ)
    (D:phaseFugacity θ 0≠phaseFugacity θ 1∧phaseFugacity θ 2≠phaseFugacity θ 3):
    SquareFlavorRegular (phaseFugacity θ):=
  ⟨phaseFugacity_nonzero θ,D.1,D.2,phase_pair_not_inverse P (by decide),
    phase_pair_not_inverse P (by decide),phase_pair_not_inverse P (by decide),
    phase_pair_not_inverse P (by decide),phaseFugacity_balanced P⟩

theorem cross_inverse_div_defect_nonzero {a b:ℂ}(na:a≠0)(nb:b≠0)(E:a*b≠1):
    1-b⁻¹/a≠0:=by
  intro X
  apply E
  have H:=sub_eq_zero.mp X
  field_simp [na,nb] at H
  linear_combination H

theorem different_inverse_mul_defect_nonzero {a b:ℂ}(nb:b≠0)(E:a≠b):
    1-a*b⁻¹≠0:=by
  intro X;apply E
  have H:=sub_eq_zero.mp X
  field_simp [nb] at H
  exact H.symm

theorem different_div_defect_nonzero {a b:ℂ}(nb:b≠0)(E:a≠b):
    1-a/b≠0:=by
  rw [div_eq_mul_inv]
  exact different_inverse_mul_defect_nonzero nb E

theorem numerator2_defect_only {Y:Flavors}(R:SquareFlavorRegular Y):
    letterDefect Y (Y 2)⁻¹ 2=0∧∀a:Fin 4,a≠2→letterDefect Y (Y 2)⁻¹ a≠0:=by
  refine ⟨?_,?_⟩
  · change 1-Y 2*(Y 2)⁻¹=0
    rw [mul_inv_cancel₀ (R.ny 2),sub_self]
  · intro a ne
    fin_cases a
    · exact cross_inverse_div_defect_nonzero (R.ny 0) (R.ny 2) R.cross02
    · exact cross_inverse_div_defect_nonzero (R.ny 1) (R.ny 2) R.cross12
    · exact False.elim (ne rfl)
    · exact different_inverse_mul_defect_nonzero (R.ny 2) R.upperPair.symm

theorem numerator3_defect_only {Y:Flavors}(R:SquareFlavorRegular Y):
    letterDefect Y (Y 3)⁻¹ 3=0∧∀a:Fin 4,a≠3→letterDefect Y (Y 3)⁻¹ a≠0:=by
  refine ⟨?_,?_⟩
  · change 1-Y 3*(Y 3)⁻¹=0
    rw [mul_inv_cancel₀ (R.ny 3),sub_self]
  · intro a ne
    fin_cases a
    · exact cross_inverse_div_defect_nonzero (R.ny 0) (R.ny 3) R.cross03
    · exact cross_inverse_div_defect_nonzero (R.ny 1) (R.ny 3) R.cross13
    · exact different_inverse_mul_defect_nonzero (R.ny 3) R.upperPair
    · exact False.elim (ne rfl)

theorem denominator0_defect_only {Y:Flavors}(R:SquareFlavorRegular Y):
    letterDefect Y (Y 0) 0=0∧∀a:Fin 4,a≠0→letterDefect Y (Y 0) a≠0:=by
  refine ⟨?_,?_⟩
  · change 1-Y 0/Y 0=0
    rw [div_self (R.ny 0),sub_self]
  · intro a ne
    fin_cases a
    · exact False.elim (ne rfl)
    · exact different_div_defect_nonzero (R.ny 1) R.lowerPair
    · exact sub_ne_zero.mpr (fun e=>R.cross02 (by
        change 1=Y 2*Y 0 at e
        rw [mul_comm,←e]))
    · exact sub_ne_zero.mpr (fun e=>R.cross03 (by
        change 1=Y 3*Y 0 at e
        rw [mul_comm,←e]))

theorem denominator1_defect_only {Y:Flavors}(R:SquareFlavorRegular Y):
    letterDefect Y (Y 1) 1=0∧∀a:Fin 4,a≠1→letterDefect Y (Y 1) a≠0:=by
  refine ⟨?_,?_⟩
  · change 1-Y 1/Y 1=0
    rw [div_self (R.ny 1),sub_self]
  · intro a ne
    fin_cases a
    · exact different_div_defect_nonzero (R.ny 0) R.lowerPair.symm
    · exact False.elim (ne rfl)
    · exact sub_ne_zero.mpr (fun e=>R.cross12 (by
        change 1=Y 2*Y 1 at e
        rw [mul_comm,←e]))
    · exact sub_ne_zero.mpr (fun e=>R.cross13 (by
        change 1=Y 3*Y 1 at e
        rw [mul_comm,←e]))

namespace ActualFourFlavorSquare
theorem principal_square_isolated_after_orientation {θ:Angles}(P:principalAngles θ)
    (A:integerIndependent θ){ξ η:Fin 3→ℂ}(Q:ActualFourFlavorSquare (phaseFugacity θ) ξ η)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (budget:(chiralActiveSet (phaseFugacity θ) ξ η).card≤4):
    ∃l u:Bool,Q.L.IsolatedBoundary (orientDoublets (phaseFugacity θ) l u) ξ η:=by
  obtain ⟨l,u,Z_A,Z_B,P_C,P_D⟩:=Q.orient_ratio_values (phaseFugacity_nonzero θ) nx
  let Y':=orientDoublets (phaseFugacity θ) l u
  have P':principalAngles (orientDoublets θ l u):=orientDoublets_principal P l u
  have D:=generic_principal_doublets_distinct P A
  have DD:Y' 0≠Y' 1∧Y' 2≠Y' 3:=by
    unfold Y'
    cases l<;>cases u<;>simp [orientDoublets,D.1,D.1.symm,D.2,D.2.symm]
  have F:SquareFlavorRegular Y':=by
    change orientDoublets (phaseFugacity θ) l u 0≠orientDoublets (phaseFugacity θ) l u 1∧
      orientDoublets (phaseFugacity θ) l u 2≠orientDoublets (phaseFugacity θ) l u 3 at DD
    rw [←orientDoublets_phase θ l u] at DD
    rw [show Y'=phaseFugacity (orientDoublets θ l u) from (orientDoublets_phase θ l u).symm]
    exact square_flavor_regular_of_principal_distinct P' DD
  have HA:=numerator2_defect_only F
  have HB:=numerator3_defect_only F
  have HC:=denominator0_defect_only F
  have HD:=denominator1_defect_only F
  refine ⟨l,u,⟨nx,nz,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change letterDefect Y' (η Q.L.u/ξ Q.L.x) 2=0
    rw [Z_A];exact HA.1
  · change letterDefect Y' (η Q.L.u/ξ Q.L.y) 0=0
    rw [P_C];exact HC.1
  · change letterDefect Y' (η Q.L.v/ξ Q.L.y) 3=0
    rw [Z_B];exact HB.1
  · change letterDefect Y' (η Q.L.v/ξ Q.L.x) 1=0
    rw [P_D];exact HD.1
  · change ∀a:Fin 4,a≠2→letterDefect Y' (η Q.L.u/ξ Q.L.x) a≠0
    rw [Z_A];exact HA.2
  · change ∀a:Fin 4,a≠3→letterDefect Y' (η Q.L.v/ξ Q.L.y) a≠0
    rw [Z_B];exact HB.2
  · change ∀a:Fin 4,a≠0→letterDefect Y' (η Q.L.u/ξ Q.L.y) a≠0
    rw [P_C];exact HC.2
  · change ∀a:Fin 4,a≠1→letterDefect Y' (η Q.L.v/ξ Q.L.x) a≠0
    rw [P_D];exact HD.2
  · intro j hj
    exact (orientDoublets_edge_regular _ l u _ _).mpr (Q.outside_upper_regular budget hj Q.L.x)
  · intro j hj
    exact (orientDoublets_edge_regular _ l u _ _).mpr (Q.outside_upper_regular budget hj Q.L.y)
  · intro i hi
    exact (orientDoublets_edge_regular _ l u _ _).mpr (Q.outside_lower_regular budget hi Q.L.u)
  · intro i hi
    exact (orientDoublets_edge_regular _ l u _ _).mpr (Q.outside_lower_regular budget hi Q.L.v)

end ActualFourFlavorSquare

#print axioms ActualFourFlavorSquare.principal_square_isolated_after_orientation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
