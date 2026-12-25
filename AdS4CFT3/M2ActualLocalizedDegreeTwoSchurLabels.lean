import AdS4CFT3.M2ActualLocalizedDegreeTwoSchurMixing

/-! # The nonorthogonal measured packets are the ordinary degree-two Schur formulas

The identity trace permutation at two slots is the physical
block product of the two single-slot traces; the two-cycle
is the genuine length-two trace. The original measured
quotient diagonal map therefore sends the actual plus/minus
packets to (p₁²±p₂)/2, the standard degree-two Schur
polynomial formulas for partitions (2) and (1,1).
This fixes the same classical normalization whose localized
cross Gram was proved strictly positive, rather than merely
identifying arbitrary unnormalized vectors.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualLocalizedDegreeTwoSchurLabels
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType TraceCoefficients represented blockTrace actualProtectedGram)
open M2ActualDegreeTwoLocalizedGapWeight (twoCycle)
open M2ActualLocalizedDegreeTwoSchurMixing
  (identityPacket twoCyclePacket schurPlus schurMinus actual_schur_cross_strictly_positive)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap diagTrace diagMap_apply)
open M2ActualProtectedDiagonalBlockProduct (actual_diag_block)
open M2ActualProtectedDiagonalPowerTraces (actual_single_cycle_powerSum)
open M2ActualProtectedSymmetricQuotient (measuredSymmetricEquiv represented_diagonal)
variable {N:ℕ}

theorem original_delta_packet_diag (s:TraceType 2):
    diagMap N 2 (Pi.single s 1)=diagTrace s:=by
  rw [diagMap_apply,Finset.sum_eq_single s]
  · simp
  · intro t _ H
    simp [Pi.single_eq_of_ne H]
  · simp

theorem identity_diag_power_square:
    diagMap N 2 identityPacket=(psum (Fin N) ℂ 1)^2:=by
  rw [identityPacket,original_delta_packet_diag]
  have E:blockTrace (1:TraceType 1) (1:TraceType 1)=(1:TraceType 2):=by decide
  have F:(finRotate 1)=(1:TraceType 1):=by decide
  rw [←E,actual_diag_block,←F,actual_single_cycle_powerSum,pow_two]

theorem two_cycle_diag_power_sum:diagMap N 2 twoCyclePacket=psum (Fin N) ℂ 2:=by
  rw [twoCyclePacket,original_delta_packet_diag]
  have E:twoCycle=finRotate 2:=by decide
  rw [E,show (2:ℕ)=1+1 from rfl,actual_single_cycle_powerSum]

theorem exact_measured_schur_plus_diagonal:
    ((measuredSymmetricEquiv N 2 (represented N schurPlus)):DiagPoly N)=
      (1/2:ℂ) • ((psum (Fin N) ℂ 1)^2+psum (Fin N) ℂ 2):=by
  rw [represented_diagonal,schurPlus,map_smul,map_add,identity_diag_power_square,two_cycle_diag_power_sum]

theorem exact_measured_schur_minus_diagonal:
    ((measuredSymmetricEquiv N 2 (represented N schurMinus)):DiagPoly N)=
      (1/2:ℂ) • ((psum (Fin N) ℂ 1)^2-psum (Fin N) ℂ 2):=by
  rw [represented_diagonal,schurMinus,map_smul,map_sub,identity_diag_power_square,two_cycle_diag_power_sum]

theorem actual_degree_two_Schur_nonorthogonal (hN:2≤N):
    (((measuredSymmetricEquiv N 2 (represented N schurPlus)):DiagPoly N)=
      (1/2:ℂ) • ((psum (Fin N) ℂ 1)^2+psum (Fin N) ℂ 2))∧
    (((measuredSymmetricEquiv N 2 (represented N schurMinus)):DiagPoly N)=
      (1/2:ℂ) • ((psum (Fin N) ℂ 1)^2-psum (Fin N) ℂ 2))∧
    0<(actualProtectedGram schurPlus schurMinus N).re:=
  ⟨exact_measured_schur_plus_diagonal,exact_measured_schur_minus_diagonal,actual_schur_cross_strictly_positive hN⟩

end M2ActualLocalizedDegreeTwoSchurLabels
#print axioms AdS4CFT3.M2ActualLocalizedDegreeTwoSchurLabels.actual_degree_two_Schur_nonorthogonal
