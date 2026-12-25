import AdS4CFT3.TwistedABJMRankThreeLevelOneUniversalSample
import AdS4CFT3.TwistedABJMRankThreeLevelOneQuarticLeading
import AdS4CFT3.TwistedABJMRankThreeLevelOneFullyPolynomial
/-! # Open physical exclusion of the isolated square near the rational example
The two universally canceled, jointly polynomial equations have
no common algebraic root at either inequivalent orientation of
the exact rational principal point. The nonzero quartic leading
coefficient gives uniform local compactness of candidate roots.
Thus both no-root conditions persist on actual open parameter
neighborhoods. The simultaneous doublet swap transfers them to
all four orientations at nearby physical principal points.
This is stronger than a single resonant sample certificate;
for generic finite-order principal chemistry it removes the
remaining finite chiral square branch. Pure-Weyl boundaries and
compactness on the sample resonance itself remain separate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

theorem matter_nonzero_implies_regular {Y:Flavors}{r:ℂ}(M:matter Y r≠0):
    regular Y r:=by
  constructor
  · intro E;apply M;unfold matter;rw [E,zero_div,mul_zero]
  · intro E;apply M;unfold matter;rw [E,div_zero,mul_zero]

theorem rational_unit_sample_regular_mutual:
    regular rationalSquareY ((rationalSquareY 0*rationalSquareY 1)⁻¹):=by
  have E:rationalSquareR=(rationalSquareY 0*rationalSquareY 1)⁻¹:=by
    apply level_one_exterior_ratio_inverse rational_square_nonzero
    norm_num [rationalSquareY,rationalSquareR]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  rw [←E]
  apply matter_nonzero_implies_regular
  rw [rational_square_matter_exterior]
  norm_num

theorem rational_swap_sample_regular_mutual:
    regular rationalSquareSwapY ((rationalSquareSwapY 0*rationalSquareSwapY 1)⁻¹):=by
  change regular (orientDoublets rationalSquareY true false) ((rationalSquareY 1*rationalSquareY 0)⁻¹)
  rw [mul_comm (rationalSquareY 1),orientDoublets_regular]
  exact rational_unit_sample_regular_mutual

theorem rational_square_denominator_distinct:rationalSquareY 0≠rationalSquareY 1:=by
  intro E;have H:=congrArg Complex.re E
  norm_num [rationalSquareY,Complex.div_re,Complex.mul_re,Complex.add_re,Complex.normSq_apply] at H

theorem rational_square_quartic_leading_nonzero:levelOneQuarticLeading rationalSquareY≠0:=by
  unfold levelOneQuarticLeading
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (rational_square_nonzero 0))
    (rational_square_nonzero 2)) ?_
  intro E
  have H:=congrArg Complex.re E
  norm_num [rationalSquareY,Complex.sub_re,Complex.mul_re,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im,Complex.normSq_apply] at H

theorem rational_square_swap_quartic_leading_nonzero:levelOneQuarticLeading rationalSquareSwapY≠0:=by
  unfold levelOneQuarticLeading
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (rational_square_swap_nonzero 0))
    (rational_square_swap_nonzero 2)) ?_
  intro E
  have H:=congrArg Complex.re E
  norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,Complex.sub_re,Complex.mul_re,
    Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,Complex.normSq_apply] at H

theorem rational_joint_no_common_roots(z:ℂ)
    (P:levelOneSquareQuartic rationalSquareY z=0)
    (Q:levelOneSquareJointSecondary rationalSquareY z=0):False:=by
  have E:((rationalSquareY 0*rationalSquareY 1)⁻¹)=rationalSquareR:=by
    apply rational_square_ratio_power
    simp only [one_pow,one_mul,pow_one]
    exact mul_inv_cancel₀ (mul_ne_zero (rational_square_nonzero 0) (rational_square_nonzero 1))
  rw [level_one_joint_secondary_identity rational_square_nonzero rational_square_denominator_distinct
    rational_unit_sample_regular_mutual,E] at Q
  have N:=mul_ne_zero (mul_ne_zero (mul_ne_zero (rational_square_nonzero 0) (rational_square_nonzero 2))
    (sub_ne_zero.mpr rational_square_denominator_distinct))
    (level_one_mutual_den_nonzero rational_square_nonzero rational_unit_sample_regular_mutual)
  exact rational_universal_no_common_roots z P ((mul_eq_zero.mp Q).resolve_left N)

theorem rational_swap_joint_no_common_roots(z:ℂ)
    (P:levelOneSquareQuartic rationalSquareSwapY z=0)
    (Q:levelOneSquareJointSecondary rationalSquareSwapY z=0):False:=by
  have E:((rationalSquareSwapY 0*rationalSquareSwapY 1)⁻¹)=rationalSquareR:=by
    apply rational_square_swap_ratio_power
    simp only [one_pow,one_mul,pow_one]
    exact mul_inv_cancel₀ (mul_ne_zero (rational_square_swap_nonzero 0) (rational_square_swap_nonzero 1))
  have D:rationalSquareSwapY 0≠rationalSquareSwapY 1:=rational_square_denominator_distinct.symm
  rw [level_one_joint_secondary_identity rational_square_swap_nonzero D rational_swap_sample_regular_mutual,E] at Q
  have N:=mul_ne_zero (mul_ne_zero (mul_ne_zero (rational_square_swap_nonzero 0) (rational_square_swap_nonzero 2))
    (sub_ne_zero.mpr D)) (level_one_mutual_den_nonzero rational_square_swap_nonzero rational_swap_sample_regular_mutual)
  exact rational_swap_universal_no_common_roots z P ((mul_eq_zero.mp Q).resolve_left N)

#print axioms rational_joint_no_common_roots
#print axioms rational_swap_joint_no_common_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
