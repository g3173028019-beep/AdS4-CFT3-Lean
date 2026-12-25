import AdS4CFT3.TwistedABJMActualComplementaryCompetitionPhysical

/-! # Concrete complementary mixed-versus-native signed pressure obstruction.

At these genuine physical split sources the canonical tripled
actual positive mixed competitor has a strict coefficient gap
over the native selected prediction. There is no transverse
correction hypothesis in the conclusion. A full signed sum whose
upper pressure is the smaller native prediction must contain
negative-real ACTUAL orbital eigenvalues at the larger competing
scale. Its complete signed value is not assumed nonzero.
The only microscopic leading input is the actual base selected
handle limit; no assertion of the complete signed asymptotic is
made. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def actualComplementaryGapNativeCoefficient(κ:ℕ):ℝ:=
  selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles actualComplementaryGapSample)

def actualComplementaryGapMixedCoefficient(κ:ℕ):ℝ:=
  selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample/Real.sqrt 3

theorem actual_complementary_gap_signed_requires_negative
    {κ:ℕ}(hκ:0<κ)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (L:Tendsto (fun m:ℕ=>Real.log ‖actualComplementaryGapBaseWeight hκ m‖/physicalExtensiveScale m)
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample)))
    (H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity actualComplementaryGapTarget) H)
    (Native:∀ε:ℝ,0<ε→∀ᶠm:ℕ in atTop,
      ‖actualUniversalG3Index (m*3) (3*κ) 1
        (unit_chemical_ne_zero (actual_angle_fugacity_unit actualComplementaryGapTarget))
        actual_complementary_gap_target_balanced H‖≤
      Real.exp ((actualComplementaryGapNativeCoefficient κ+ε)*physicalExtensiveScale (m*3)))
    (γ:ℝ)(G:γ<actualComplementaryGapMixedCoefficient κ):
    ∀ᶠm:ℕ in atTop,
      (∃o:Quotient (activeWeylSetoid (m*3) (3*κ) 1 (actualPhysicalAngleFugacity actualComplementaryGapTarget)),
        actualNaturalArcSector (actualSplitAngleCenter actualComplementaryGapTarget)
          (actualSplitLowerAngle actualComplementaryGapTarget) (actualSplitUpperAngle actualComplementaryGapTarget) o=2∧
        Real.exp (γ*physicalExtensiveScale (m*3))<
          (actualUniversalHandleEigenvalue (unit_chemical_ne_zero (actual_angle_fugacity_unit actualComplementaryGapTarget))
            actual_complementary_gap_target_balanced H o).re)∧
      (∃q:Quotient (activeWeylSetoid (m*3) (3*κ) 1 (actualPhysicalAngleFugacity actualComplementaryGapTarget)),
        Real.exp (γ*physicalExtensiveScale (m*3))<
          -(actualUniversalHandleEigenvalue (unit_chemical_ne_zero (actual_angle_fugacity_unit actualComplementaryGapTarget))
            actual_complementary_gap_target_balanced H q).re):=by
  let c:=actualComplementaryGapNativeCoefficient κ
  let b:=actualComplementaryGapMixedCoefficient κ
  have C:c<b:=actual_complementary_gap_coefficient hκ
  let B0:ℝ:=(max c γ+b)/2
  have U:max c γ<b:=max_lt C G
  have Hc:c<B0:=lt_of_le_of_lt (le_max_left c γ) (by unfold B0;linarith)
  have Hg:γ<B0:=lt_of_le_of_lt (le_max_right c γ) (by unfold B0;linarith)
  have Hb:B0<b:=by unfold B0;linarith
  let e:ℝ:=(B0-c)/2
  have he:0<e:=by unfold e;linarith
  have J:c+e<B0:=by unfold e;linarith
  let Y:=actualPhysicalAngleFugacity actualComplementaryGapTarget
  let ny:=unit_chemical_ne_zero (actual_angle_fugacity_unit actualComplementaryGapTarget)
  let B:=actual_complementary_gap_target_balanced
  have P:=actual_complementary_gap_mixed_positive_pressure hκ ω hω L H HL B0 Hb
  have P':∀ᶠm:ℕ in atTop,∃o:Quotient (activeWeylSetoid (m*3) (3*κ) 1 Y),
      Real.exp (B0*physicalExtensiveScale (m*3))<(actualUniversalHandleEigenvalue ny B H o).re:=
    P.mono fun m ⟨o,_,R⟩=>⟨o,R⟩
  have N:=actual_negative_orbit_cyclic_pressure (3*κ) 1 Y H ny B (c+e) B0 γ J Hg P' (Native e he)
  have Pos:=actual_complementary_gap_mixed_positive_pressure hκ ω hω L H HL γ G
  exact Pos.and N

#print axioms actual_complementary_gap_signed_requires_negative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
