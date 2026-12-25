import AdS4CFT3.TwistedABJMRankThreeLevelOneRationalJointSample
import AdS4CFT3.TwistedABJMRankThreeLevelOneLocalCommonRootExclusion
import AdS4CFT3.TwistedABJMRankThreeSquareRationalActualExclusion
import AdS4CFT3.TwistedABJMAllGenusGaugeIndependentLimit
/-! # Joint polynomial compactness turns the two exact rational sample certificates into a physical neighborhood. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
theorem level_one_joint_certificate_no_reduced_root
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(D:Y 0≠Y 1)
    (No:∀z:ℂ,levelOneSquareQuartic Y z=0→levelOneSquareJointSecondary Y z≠0):
    ¬SquareReducedRoot 1 1 Y:=by
  rintro ⟨z,r,H,T,P,Q⟩
  exact No z (level_one_actual_square_quartic_zero ny B H T P)
    (level_one_actual_joint_secondary_zero ny B D H T Q)

theorem rational_principal_open_no_reduced_square:
    ∀ᶠθ in 𝓝 rationalSquareAngles,principalAngles θ→integerIndependent θ→
      ∀l u:Bool,¬SquareReducedRoot 1 1 (orientDoublets (phaseFugacity θ) l u):=by
  have E:=rational_square_phase_realization
  have A:∀ᶠY in 𝓝 rationalSquareY,balanced Y→∀z:ℂ,levelOneSquareQuartic Y z=0→
      levelOneSquareJointSecondary Y z≠0:=
    level_one_joint_no_common_roots_near _ rational_square_quartic_leading_nonzero rational_joint_no_common_roots
  have B:∀ᶠY in 𝓝 rationalSquareSwapY,balanced Y→∀z:ℂ,levelOneSquareQuartic Y z=0→
      levelOneSquareJointSecondary Y z≠0:=
    level_one_joint_no_common_roots_near _ rational_square_swap_quartic_leading_nonzero rational_swap_joint_no_common_roots
  have F:Tendsto phaseFugacity (𝓝 rationalSquareAngles) (𝓝 rationalSquareY):=by
    rw [←E];exact phase_fugacity_continuous.continuousAt.tendsto
  have G:Tendsto (fun θ=>orientDoublets (phaseFugacity θ) true false) (𝓝 rationalSquareAngles) (𝓝 rationalSquareSwapY):=
    (orientDoublets_continuous true false).continuousAt.tendsto.comp F
  filter_upwards [F.eventually A,G.eventually B] with θ H J
  intro P M
  have ny:=phaseFugacity_nonzero θ
  have bal:=phaseFugacity_balanced P
  have D:phaseFugacity θ 0≠phaseFugacity θ 1:=(generic_principal_doublets_distinct P M).1
  have H₀:=level_one_joint_certificate_no_reduced_root ny bal D (H bal)
  have H₁:=level_one_joint_certificate_no_reduced_root
    (orientDoublets_nonzero ny true false) (orientDoublets_balanced bal true false) D.symm
    (J (orientDoublets_balanced bal true false))
  exact square_no_root_all_orientations one_ne_zero ny bal H₀ H₁

#print axioms rational_principal_open_no_reduced_square
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
