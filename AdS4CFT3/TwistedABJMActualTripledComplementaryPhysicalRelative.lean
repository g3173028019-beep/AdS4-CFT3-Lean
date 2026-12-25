import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalSafeBudget
import AdS4CFT3.TwistedABJMActualTripledComplementaryRelativeDet
import AdS4CFT3.TwistedABJMActualTripledComplementaryNeutral
import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalLower

/-! # Original physical near-wall relative determinant losses on both characters
For the ordered complementary pair a<c, true natural paired Cartan
coordinates and their exact cubed lift satisfy an unconditional one-sided
relative comparison of BOTH original transverse determinants against the
original neutral block. The loss is explicitly O(N log N), since the
physical two-phase separation and the nonaligned-pair phase margin are
positive constants depending only on the fixed chemical sources.
No upper relative estimate or general split-source estimate is claimed. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}
set_option backward.isDefEq.respectTransparency false

def actualComplementaryRelativeLoss(N:ℕ)(a c:ℝ):ℝ:=
    2*(N:ℝ)*Real.log (1+(8*(N:ℝ)/(3*‖twistPhase (actualComplementaryB a c) 0-
      twistPhase (actualComplementaryB a c) 1‖^2))*(4*(N:ℝ)*actualComplementarySafeSlopeConstant a c))

attribute [local irreducible] block in
theorem actual_complementary_physical_relative_blocks(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ))):
    let Y₀:=actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))
    Real.log ‖(block ω ((3*κ:ℕ):ℂ) Y₀ u v 0).det‖-Real.log ‖(block ω ((3*κ:ℕ):ℂ) Y₀ u v 1).det‖≤actualComplementaryRelativeLoss N a c∧
    Real.log ‖(block ω ((3*κ:ℕ):ℂ) Y₀ u v 0).det‖-Real.log ‖(block ω ((3*κ:ℕ):ℂ) Y₀ u v 2).det‖≤actualComplementaryRelativeLoss N a c:=by
  dsimp only
  let b:=actualComplementaryB a c
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ
  let g:=actualPairSlopes b u v
  have S:=actual_split_paired_cartan_in_strip κ (actualComplementaryAngles a c) x δ OK
  have U:=actual_complementary_B_unit a c
  have B:=actual_complementary_B_ne_zero a c
  have P:=actual_complementary_phase_ne a c A A' C C' (ne_of_lt AC)
  have D:=actual_complementary_physical_slopes a c A A' C C' w S u v X Y
  have E:=actual_complementary_physical_self_slopes (κ:=κ) a c A A' C C' x δ OK u v X Y
  have R:=actual_complementary_physical_regular a c A A' C C' w S u v X Y
  have Q:=actual_complementary_physical_safe_budget (κ:=κ) a c A A' C C' AC x δ OK u v X Y
  have C0:0≤actualComplementarySafeSlopeConstant a c:=(actual_complementary_safe_constant_pos a c A C' AC).le
  have T:=complementary_transverse_det_equal hω (3*κ) b B U u v
    (actual_complementary_quotient_u_ne_zero w u X) (actual_complementary_quotient_v_ne_zero w v Y) R
  have T0:=complementary_neutral_block hω (3*κ) b B u v R
  rw [actual_complementary_tripled_fugacity,T0,T.1,T.2]
  have L:=actual_complementary_neutral_logdet_relative (k:=3*κ) (by omega) g (twistPhase b)
    (twistPhase_unit b U) P (c:=3) (by norm_num) C0 D E δ Q
  have P':conj (twistPhase b 0)≠conj (twistPhase b 1):=fun H=>P (by simpa using congrArg (fun x:ℂ=>conj x) H)
  have L':=actual_complementary_neutral_logdet_relative (k:=3*κ) (by omega) g (fun t=>conj (twistPhase b t))
    (fun t=>by rw [Complex.norm_conj];exact twistPhase_unit b U t) P' (c:=3) (by norm_num) C0 D E δ Q
  rw [←map_sub,Complex.norm_conj] at L'
  exact ⟨L,L'⟩

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_physical_relative_blocks
