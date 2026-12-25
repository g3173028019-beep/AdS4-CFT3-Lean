import AdS4CFT3.TwistedABJMRankThreeSquareRationalRegularFactors
/-! # Exact Gaussian-integer Bezout certificate for the physical sample
The two remaining degree-four/degree-five factors are relatively
prime over the complex numbers. The following explicit Bezout
identity clears all Gaussian-rational denominators. Combined
with the physical excluded-factor checks it rules out the true
isolated chiral square at k=1,τ=1 for the specified orientation
of the rational unit-circle chemical sample. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rationalSquareBezoutU(z:ℂ):ℂ:=
  (174136141804036850-1994471121465068300*I)*z^4+
  (8713652606672883255-419811308217169090*I)*z^3+
  (1954899995290833690-30149387278957538895*I)*z^2+
  (-29232394767707609775+28345979508766111050*I)*z+
  4063323468811376140-1931856883423720645*I

def rationalSquareBezoutV(z:ℂ):ℂ:=
  (-52240842541211055+598341336439520490*I)*z^3+
  (-414127407420450906-120087734298658217*I)*z^2+
  (1092413138195869023+1504206464453225886*I)*z+
  655780085811261554-2184119190524152047*I

theorem rational_square_bezout_identity(z:ℂ):
    rationalSquareBezoutU z*rationalSquareQuartic z+
      rationalSquareBezoutV z*rationalSquareQuintic z=2817237331450375680000:=by
  unfold rationalSquareBezoutU rationalSquareBezoutV rationalSquareQuartic rationalSquareQuintic
  ring_nf
  simp only [I_sq]
  ring

theorem rational_square_no_common_physical_reduced_root {z r:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareY z r)
    (T:1^3*(rationalSquareY 0*rationalSquareY 1)^1*r^1=1)
    (P:rankThreeReducedA rationalSquareY z*rankThreeReducedB 1 rationalSquareY z=
      rankThreeReducedC 1 1 rationalSquareY z r*rankThreeReducedD 1 1 rationalSquareY z r)
    (Q:rankThreeReducedScale 1 1 rationalSquareY z r*
      (rankThreeReducedC 1 1 rationalSquareY z r-rankThreeReducedB 1 rationalSquareY z)=
      squareFlavorK rationalSquareY*rankThreeReducedB 1 rationalSquareY z*
        (rankThreeReducedA rationalSquareY z-rankThreeReducedC 1 1 rationalSquareY z r)):False:=by
  have E:=rational_square_ratio_power T
  subst r
  obtain ⟨A,B⟩:=original_rank_three_square_reduced_equations_clear 1 1 rational_square_nonzero H P Q
  obtain ⟨C,D⟩:=rational_square_physical_common_quartic_quintic_roots H A B
  have W:=rational_square_bezout_identity z
  rw [C,D,mul_zero,mul_zero,add_zero] at W
  norm_num at W

#print axioms rational_square_bezout_identity
#print axioms rational_square_no_common_physical_reduced_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
