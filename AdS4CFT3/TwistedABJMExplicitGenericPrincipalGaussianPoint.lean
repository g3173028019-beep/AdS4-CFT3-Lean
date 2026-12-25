import AdS4CFT3.TwistedABJMGaussianUnitSampleIndependence
import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # Explicit integer-independent positive principal rational unit point

The three Gaussian ratios (2+i)/(2−i), (3+2i)/(3−2i),
(4+i)/(4−i) lie in the first quadrant and are independently
unit modulus. Their positive principal argument fractions
are each strictly less than one fourth, so the remaining
fourth angle is positive under exact balance. The finite
Gaussian residue homomorphisms make their integer
multiplicative relation trivial; exponentiating any integer
angle relation therefore proves 1,θ₀,θ₁,θ₂ independent.
This provides an exact generic point for future physical
polynomial certificates, rather than an approximate
random-angle or a resonant root-of-unity sample. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem sampleGaussianPhase_explicit:
    sampleGaussianPhase=![3/5+4/5*I,5/13+12/13*I,15/17+8/17*I]:=by
  funext i
  fin_cases i <;>apply Complex.ext <;>
    norm_num [sampleGaussianPhase,sampleGaussianNumerator,sampleGaussianDenominator,GaussianInt.toComplex_def,
      GaussianInt.toComplex_def',Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

theorem sampleGaussianPhase_first_quadrant(i:Fin 3):
    0<(sampleGaussianPhase i).re∧0<(sampleGaussianPhase i).im:=by
  rw [sampleGaussianPhase_explicit]
  fin_cases i <;>norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_apply]

theorem sampleGaussianPhase_norm_one(i:Fin 3):‖sampleGaussianPhase i‖=1:=by
  have H:‖sampleGaussianPhase i‖^2=1:=by
    rw [←Complex.normSq_eq_norm_sq,sampleGaussianPhase_explicit]
    fin_cases i <;>norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im]
  nlinarith [norm_nonneg (sampleGaussianPhase i)]

def gaussianAnglePart(i:Fin 3):ℝ:=arg (sampleGaussianPhase i)/(2*Real.pi)
def gaussianPrincipalAngles:Angles:=
  ![gaussianAnglePart 0,gaussianAnglePart 1,gaussianAnglePart 2,
    1-(gaussianAnglePart 0+gaussianAnglePart 1+gaussianAnglePart 2)]

theorem gaussian_angle_part_bounds(i:Fin 3):0<gaussianAnglePart i∧gaussianAnglePart i<1/4:=by
  obtain ⟨R,H⟩:=sampleGaussianPhase_first_quadrant i
  have A:0<arg (sampleGaussianPhase i):=lt_of_le_of_ne (arg_nonneg_iff.mpr H.le)
    (fun E=>H.ne' (arg_eq_zero_iff.mp E.symm).2)
  have B:arg (sampleGaussianPhase i)<Real.pi/2:=
    (le_abs_self _).trans_lt (abs_arg_lt_pi_div_two_iff.mpr (Or.inl R))
  unfold gaussianAnglePart
  refine ⟨div_pos A (by positivity),?_⟩
  apply (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith

theorem gaussian_principal_angles_positive:principalAngles gaussianPrincipalAngles:=by
  obtain ⟨A0,B0⟩:=gaussian_angle_part_bounds 0
  obtain ⟨A1,B1⟩:=gaussian_angle_part_bounds 1
  obtain ⟨A2,B2⟩:=gaussian_angle_part_bounds 2
  constructor
  · intro a;fin_cases a <;>simp [gaussianPrincipalAngles] <;>linarith
  · rw [Fin.sum_univ_four]
    simp [gaussianPrincipalAngles] <;>ring

theorem gaussian_angle_part_phase(i:Fin 3):
    Complex.exp ((2*(Real.pi:ℂ)*I)*(gaussianAnglePart i:ℂ))=sampleGaussianPhase i:=by
  unfold gaussianAnglePart
  push_cast
  have P:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2*(Real.pi:ℂ)*I)*((arg (sampleGaussianPhase i):ℂ)/(2*(Real.pi:ℂ)))=
    (arg (sampleGaussianPhase i):ℂ)*I by field_simp [P]]
  have H:=norm_mul_exp_arg_mul_I (sampleGaussianPhase i)
  rw [sampleGaussianPhase_norm_one,ofReal_one,one_mul] at H
  exact H

theorem gaussian_principal_phase_first_three(i:Fin 3):
    phaseFugacity gaussianPrincipalAngles i.castSucc=sampleGaussianPhase i:=by
  have E:gaussianPrincipalAngles i.castSucc=gaussianAnglePart i:=by fin_cases i <;>rfl
  unfold phaseFugacity
  rw [E]
  exact gaussian_angle_part_phase i

theorem gaussian_principal_phase_last:
    phaseFugacity gaussianPrincipalAngles 3=(sampleGaussianPhase 0*sampleGaussianPhase 1*sampleGaussianPhase 2)⁻¹:=by
  have B:=phaseFugacity_balanced gaussian_principal_angles_positive
  unfold balanced at B
  rw [Fin.prod_univ_four] at B
  have H0:phaseFugacity gaussianPrincipalAngles 0=sampleGaussianPhase 0:=gaussian_principal_phase_first_three 0
  have H1:phaseFugacity gaussianPrincipalAngles 1=sampleGaussianPhase 1:=gaussian_principal_phase_first_three 1
  have H2:phaseFugacity gaussianPrincipalAngles 2=sampleGaussianPhase 2:=gaussian_principal_phase_first_three 2
  rw [H0,H1,H2] at B
  have N:sampleGaussianPhase 0*sampleGaussianPhase 1*sampleGaussianPhase 2≠0:=by
    apply mul_ne_zero (mul_ne_zero _ _) <;> apply norm_ne_zero_iff.mp <;> rw [sampleGaussianPhase_norm_one] <;> norm_num
  apply mul_left_cancel₀ N
  rw [B,mul_inv_cancel₀ N]

set_option maxHeartbeats 600000 in
theorem gaussian_principal_angles_integer_independent:integerIndependent gaussianPrincipalAngles:=by
  intro a b c n H
  let e:Fin 3→ℤ:=![a,b,c]
  have M:(∑i:Fin 3,(e i:ℝ)*gaussianAnglePart i)=(n:ℝ):=by
    rw [Fin.sum_univ_three]
    simpa [e,gaussianPrincipalAngles] using H
  have NC:(∑i:Fin 3,(e i:ℂ)*(gaussianAnglePart i:ℂ))=(n:ℂ):=by
    have N:=congrArg Complex.ofReal M
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast] using N
  have E:(∏i:Fin 3,sampleGaussianPhase i^(e i))=1:=by
    simp_rw [←gaussian_angle_part_phase,←Complex.exp_intCast_mul,←Complex.exp_sum]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨n,?_⟩
    calc
      _=(2*(Real.pi:ℂ)*I)*(∑i:Fin 3,(e i:ℂ)*(gaussianAnglePart i:ℂ)):=by
        rw [mul_sum]
        exact sum_congr rfl (fun i _=>by ring)
      _=_:=by rw [NC];ring
  have G:=gaussian_sample_multiplicative_independent e E
  have Z:a=0∧b=0∧c=0:=⟨by simpa [e] using G 0,by simpa [e] using G 1,by simpa [e] using G 2⟩
  refine ⟨Z.1,Z.2.1,Z.2.2,?_⟩
  rcases Z with ⟨rfl,rfl,rfl⟩
  have E':(n:ℝ)=0:=by simpa using H.symm
  exact_mod_cast E'

#print axioms gaussian_principal_angles_positive
#print axioms gaussian_principal_angles_integer_independent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
