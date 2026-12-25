import AdS4CFT3.TwistedABJMActualTripledComplementarySelfSlope
import AdS4CFT3.TwistedABJMActualTripledComplementaryPhaseSeparation
import AdS4CFT3.TwistedABJMActualTripledComplementaryInverseGap
import AdS4CFT3.TwistedABJMActualTripledComplementaryDetEquality

/-! # Two true mixed transverse logdet lower bounds on the physical paired saddle
At unequal complementary angles (a,c,π-a,π-c), the actual paired base
has same-color self dissipation at least three for each of its two
physical chiral letter pairs. The exact original Fourier determinants
inherit the polynomial inverse lower bound by genuine node similarity.
These are lower bounds for the two actual transverse determinants,
not relative logdet estimates against the base, because near-pole wall
contributions to the base determinant can be of leading order. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}
set_option backward.isDefEq.respectTransparency false

theorem actual_complementary_physical_self_slopes(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ))):
    ∀i t,3≤ -(actualPairSlopes (actualComplementaryB a c) u v t i i).im:=by
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ
  have S:=actual_split_paired_cartan_in_strip κ (actualComplementaryAngles a c) x δ OK
  intro i t
  exact actual_complementary_pair_self_lower _ (actual_complementary_B_ne_zero a c) (v i/u i)
    (actual_complementary_physical_regular a c A A' C C' w S u v X Y i i) t
    (actual_complementary_self_unit a c x δ u v X Y i t)
    (actual_complementary_quotient_upper_half_plane a c w S u v X Y i i t)

def actualComplementaryLogLower(N:ℕ)(a c:ℝ):ℝ:=
    (2*(N:ℝ))*Real.log (3*‖twistPhase (actualComplementaryB a c) 0-twistPhase (actualComplementaryB a c) 1‖^2/(8*(N:ℝ)))

attribute [local irreducible] block in
theorem actual_complementary_split_block_logdet_lower(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)(hN:0<N)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a≠c)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ))):
    actualComplementaryLogLower N a c≤ Real.log ‖(block ω ((3*κ:ℕ):ℂ)
      (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))) u v 1).det‖∧
    actualComplementaryLogLower N a c≤ Real.log ‖(block ω ((3*κ:ℕ):ℂ)
      (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))) u v 2).det‖:=by
  let b:=actualComplementaryB a c
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ
  have S:=actual_split_paired_cartan_in_strip κ (actualComplementaryAngles a c) x δ OK
  have U:=actual_complementary_B_unit a c
  have B:=actual_complementary_B_ne_zero a c
  have P:=actual_complementary_phase_ne a c A A' C C' AC
  have D:=actual_complementary_physical_slopes a c A A' C C' w S u v X Y
  have E:=actual_complementary_physical_self_slopes (κ:=κ) a c A A' C C' x δ OK u v X Y
  have R:=actual_complementary_physical_regular a c A A' C C' w S u v X Y
  have T:=complementary_transverse_det_equal hω (3*κ) b B U u v
    (actual_complementary_quotient_u_ne_zero w u X) (actual_complementary_quotient_v_ne_zero w v Y) R
  rw [actual_complementary_tripled_fugacity,T.1,T.2]
  have L:=actual_twisted_logdet_lower hN (k:=3*κ) (by omega) (actualPairSlopes b u v) (twistPhase b)
    (twistPhase_unit b U) P (c:=3) (by norm_num) D E
  have P':conj (twistPhase b 0)≠conj (twistPhase b 1):=fun H=>P (by simpa using congrArg (fun x:ℂ=>conj x) H)
  have L':=(actual_twisted_logdet_lower hN (k:=3*κ) (by omega) (actualPairSlopes b u v)
    (fun t=>conj (twistPhase b t)) (fun t=>by rw [Complex.norm_conj];exact twistPhase_unit b U t)
    P' (c:=3) (by norm_num) D E)
  rw [←map_sub,Complex.norm_conj] at L'
  exact ⟨L,L'⟩

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_split_block_logdet_lower
