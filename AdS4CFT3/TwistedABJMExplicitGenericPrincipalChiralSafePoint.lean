import AdS4CFT3.TwistedABJMExplicitGenericPrincipalGaussianPoint
import AdS4CFT3.TwistedABJMGaussianSampleChiralModularCertificate
import AdS4CFT3.TwistedABJMRankThreeLevelOneDenseGenericRegion
/-! # Explicit generic positive principal point with both chiral resultants safe

The Gaussian rational independent phase point is a genuine
positive principal unit quartet; the localized complex
sample realizes those exact fugacities. The small-field
Bezout certificates lift to nonzero complex resultants in
both actual isolated-square orientations. Hence this
particular generic physical point has no genuine finite
nonzero chiral rank-three limit at level one and τ=1,
not merely an unspecified generic point near the earlier
resonant rational fixture. Pure Weyl quotient boundaries
are a separate remaining algebraic question. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def gaussianPrincipalPoint:PrincipalAnglePoint:=⟨gaussianPrincipalAngles,gaussian_principal_angles_positive⟩

theorem gaussian_sample_complex_is_principal_phase:
    gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors=phaseFugacity gaussianPrincipalAngles:=by
  rw [gaussian_sample_complex_flavors]
  funext i
  fin_cases i
  · change (3/5+4/5*I:ℂ)=phaseFugacity gaussianPrincipalAngles 0
    have T:phaseFugacity gaussianPrincipalAngles 0=sampleGaussianPhase 0:=gaussian_principal_phase_first_three 0
    rw [T,sampleGaussianPhase_explicit]
    rfl
  · change (5/13+12/13*I:ℂ)=phaseFugacity gaussianPrincipalAngles 1
    have T:phaseFugacity gaussianPrincipalAngles 1=sampleGaussianPhase 1:=gaussian_principal_phase_first_three 1
    rw [T,sampleGaussianPhase_explicit]
    rfl
  · change (15/17+8/17*I:ℂ)=phaseFugacity gaussianPrincipalAngles 2
    have T:phaseFugacity gaussianPrincipalAngles 2=sampleGaussianPhase 2:=gaussian_principal_phase_first_three 2
    rw [T,sampleGaussianPhase_explicit]
    rfl
  · change (-943/1105-576/1105*I:ℂ)=phaseFugacity gaussianPrincipalAngles 3
    rw [gaussian_principal_phase_last,sampleGaussianPhase_explicit]
    apply Complex.ext <;>norm_num [Complex.inv_re,Complex.inv_im,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

theorem gaussian_principal_point_resultants_safe:
    gaussianPrincipalPoint∈levelOneResultantSafePrincipal:=by
  have B:=phaseFugacity_balanced gaussian_principal_angles_positive
  have E0:=gaussian_complex_zero_resultant_nonzero
  rw [gaussian_sample_complex_is_principal_phase,levelOneQuarticGeneric_physical B,levelOneSecondaryGeneric_physical] at E0
  have E1:=gaussian_complex_one_resultant_nonzero
  rw [gaussian_sample_complex_is_principal_phase,
    levelOneQuarticGeneric_physical (orientDoublets_balanced B true false),
    levelOneSecondaryGeneric_physical] at E1
  exact ⟨E0,E1⟩

theorem gaussian_principal_point_finite_chiral_excluded:
    PrincipalFiniteChiralExcluded 3 1 1 gaussianPrincipalAngles:=
  level_one_resultant_safe_finite_chiral_excluded gaussianPrincipalPoint gaussian_principal_point_resultants_safe
    gaussian_principal_angles_integer_independent

#print axioms gaussian_principal_point_resultants_safe
#print axioms gaussian_principal_point_finite_chiral_excluded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
