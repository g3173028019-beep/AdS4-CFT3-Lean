import AdS4CFT3.TwistedABJMRankThreeHalfTurnPairedFlavorNoBoundary
import AdS4CFT3.TwistedABJMQuotientInverseFlavorNodeMirror
/-! # The antipodal repeated-upper physical boundary is also excluded

The half-turn paired family is closed under chemical inversion.
Unit moduli remain unit after inversion. Use the *full monic
quotient* node mirror, which keeps multiplicity even on
singular Weyl strata, then apply the checked repeated-lower
slope contradiction. At k=τ=1 neither gauge node may carry
an actual matter-regular quotient root with eigenvalue tuple
x,x,-x in this paired physical family. This does not exclude
pure-Weyl boundaries with a different singleton ratio or
unpaired physical chemical potentials. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem half_turn_flavor_inverse(a b:ℂ):
    quotientInverseFlavor (halfTurnFlavor a b)=halfTurnFlavor a⁻¹ b⁻¹:=by
  funext i
  fin_cases i <;>simp [quotientInverseFlavor,halfTurnFlavor]

theorem half_turn_actual_repeated_upper_singleton_excluded {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (z:CoeffPoint 3)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 (halfTurnFlavor a b) (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:upperTuple z i=upperTuple z j)(E:(univ\{i,j}:Finset (Fin 3))={h}):
    upperTuple z h/upperTuple z i≠ -1:=by
  have ha:a≠0:=by intro E;rw [E,norm_zero] at Ua;exact zero_ne_one Ua
  have hb:b≠0:=by intro E;rw [E,norm_zero] at Ub;exact zero_ne_one Ub
  have H:=actual_inverse_flavor_node_swap_preserves_regular_quotient (half_turn_flavor_nonzero ha hb)
    (half_turn_flavor_balanced ha hb) z R Q
  rw [half_turn_flavor_inverse] at H
  have A:‖a⁻¹‖=1:=by simp [Ua]
  have B:‖b⁻¹‖=1:=by simp [Ub]
  exact half_turn_actual_repeated_lower_singleton_excluded A B (quotientNodeSwap z) H.1 H.2 ne eq E

theorem half_turn_actual_antipodal_singleton_exclusion {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (z:CoeffPoint 3)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 (halfTurnFlavor a b) (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(E:(univ\{i,j}:Finset (Fin 3))={h}):
    (lowerTuple z i=lowerTuple z j→lowerTuple z h/lowerTuple z i≠ -1)∧
    (upperTuple z i=upperTuple z j→upperTuple z h/upperTuple z i≠ -1):=
  ⟨fun eq=>half_turn_actual_repeated_lower_singleton_excluded Ua Ub z R Q ne eq E,
    fun eq=>half_turn_actual_repeated_upper_singleton_excluded Ua Ub z R Q ne eq E⟩

#print axioms half_turn_actual_repeated_upper_singleton_excluded
#print axioms half_turn_actual_antipodal_singleton_exclusion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
