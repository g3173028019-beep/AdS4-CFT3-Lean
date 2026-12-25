import AdS4CFT3.TwistedABJMActualSplitWallSlopeSelfBound
import AdS4CFT3.TwistedABJMActualHandleNormalizedLogFactors
/-!
# Exact diagonal residue of the actual split four-chiral handle

The residue is measured at the very same paired Cartan point as
the original logarithmic Jacobian. The diagonal weight 2 Dii
and its four actual chiral factors multiply to
8 (sin a + sin b) cos(delta_i). At a simple wall cos is uniformly
positive. At a collapsed complementary doublet the extra cosine
is essential; the strict split residue asymptotic is not a
uniform-in-splitting estimate.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set
variable {N k:ℕ}

def actualSplitDiagonalDiss(a b v:ℝ):ℝ:=
  -(actualSplitNaturalSlope a b (actualFixedAngleLogPoint v 0)).im

def actualSplitDiagonalChiral(a b v:ℝ):ℝ:=
  4*(Real.sin a-Real.sin v)*(Real.sin b+Real.sin v)

theorem actual_split_diagonal_diss_formula(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    actualSplitDiagonalDiss a b v=Real.cos v*
      (1/(Real.sin a-Real.sin v)+1/(Real.sin b+Real.sin v)):=by
  let s:=actualFixedAngleLogPoint v 0
  have S:actualSplitNaturalStrip a b s:=(actual_split_allowed_angle_strip a b 0 v).mpr V
  have T:=actual_split_natural_trig a b P s S
  have SI:s.im=v:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  have SR:s.re=0:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  rw [SI] at T
  have A:0<Real.sin a-Real.sin v:=by linarith [T.2.2]
  have B:0<Real.sin b+Real.sin v:=by linarith [T.2.1]
  change -(actualSplitNaturalSlope a b s).im=_
  unfold actualSplitNaturalSlope
  rw [Complex.sub_im,actual_split_natural_slope_numerator_im a b P s S,
      actual_split_natural_slope_denominator_im a b P s S]
  simp only [SI,SR,Real.cosh_zero,mul_one]
  have X:Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))=(Real.sin b+Real.sin v)^2:=by
    rw [Complex.normSq_apply,(show (Complex.sinh s+I*(Real.sin b:ℂ)).re=0 by
      simp [Complex.add_re,Complex.mul_re,(actual_split_sinh_parts s).1,SR]),
      (show (Complex.sinh s+I*(Real.sin b:ℂ)).im=Real.sin b+Real.sin v by
      simp [Complex.add_im,Complex.mul_im,(actual_split_sinh_parts s).2,SR,SI,add_comm,←Complex.ofReal_sin])]
    ring
  have Y:Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ))=(Real.sin a-Real.sin v)^2:=by
    rw [Complex.normSq_apply,(show (Complex.sinh s-I*(Real.sin a:ℂ)).re=0 by
      simp [Complex.sub_re,Complex.mul_re,(actual_split_sinh_parts s).1,SR]),
      (show (Complex.sinh s-I*(Real.sin a:ℂ)).im=Real.sin v-Real.sin a by
      simp [Complex.sub_im,Complex.mul_im,(actual_split_sinh_parts s).2,SR,SI,←Complex.ofReal_sin])]
    ring
  rw [X,Y]
  field_simp [A.ne',B.ne'] <;> ring

theorem actual_split_diagonal_chiral_original(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (v:ℝ)(V:v∈actualSplitAllowedAngles (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    let q:=Complex.exp (actualFixedAngleLogPoint v 0+I*(actualSplitAngleCenter θ:ℂ))
    ∏a:Fin 4,‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q a‖=
      actualSplitDiagonalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) v:=by
  dsimp only
  let s:=actualFixedAngleLogPoint v 0
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let q:=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))
  have S:actualSplitNaturalStrip A B s:=(actual_split_allowed_angle_strip A B 0 v).mpr V
  have TR:=actual_split_natural_trig A B (actual_split_centered_parameters θ P Bal).1 s S
  have SI:s.im=v:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  have SR:s.re=0:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  rw [SI] at TR
  have U:0<Real.sin A-Real.sin v:=by linarith [TR.2.2]
  have L:0<Real.sin B+Real.sin v:=by linarith [TR.2.1]
  have X:Complex.sinh s=(Real.sin v:ℂ)*I:=by
    have E:s=(v:ℂ)*I:=by simp [s,actualFixedAngleLogPoint]
    rw [E,Complex.sinh_mul_I,Complex.ofReal_sin]
  change (∏a:Fin 4,‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q a‖)=_
  rw [Fin.prod_univ_four,show
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 0‖*
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 1‖*
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 2‖*
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 3‖=
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 0*
        normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 1‖*
      ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 2*
        normalizedMatterFactor (actualPhysicalAngleFugacity θ) q 3‖ by simp only [norm_mul];ring]
  change ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 0*
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 1‖*
    ‖normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 2*
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 3‖=_
  rw [actual_split_physical_lower_product θ Bal s,actual_split_physical_upper_product θ Bal s,X]
  rw [show (Real.sin v:ℂ)*I-I*(Real.sin A:ℂ)=-((Real.sin A-Real.sin v:ℝ):ℂ)*I by push_cast;ring,
    show (Real.sin v:ℂ)*I+I*(Real.sin B:ℂ)=((Real.sin B+Real.sin v:ℝ):ℂ)*I by push_cast;ring]
  simp only [norm_mul,norm_neg,norm_ofNat,Complex.norm_exp,SR,Real.exp_zero,mul_one,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos U,abs_of_pos L]
  unfold actualSplitDiagonalChiral
  ring

theorem actual_split_diagonal_residue(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    (2*actualSplitDiagonalDiss a b v)*actualSplitDiagonalChiral a b v=
      8*(Real.sin a+Real.sin b)*Real.cos v:=by
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  have A:0<Real.sin a-Real.sin v:=by linarith [T.2.2]
  have B:0<Real.sin b+Real.sin v:=by linarith [T.2.1]
  rw [actual_split_diagonal_diss_formula a b v P V,actualSplitDiagonalChiral]
  field_simp [A.ne',B.ne'] <;> ring

theorem actual_split_diagonal_double_residue(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    (2*actualSplitDiagonalDiss a b v)^2*actualSplitDiagonalChiral a b v=
      16*(Real.sin a+Real.sin b)^2*Real.cos v^2/
        ((Real.sin a-Real.sin v)*(Real.sin b+Real.sin v)):=by
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  have A:0<Real.sin a-Real.sin v:=by linarith [T.2.2]
  have B:0<Real.sin b+Real.sin v:=by linarith [T.2.1]
  rw [actual_split_diagonal_diss_formula a b v P V,actualSplitDiagonalChiral]
  field_simp [A.ne',B.ne'] <;> ring

#print axioms actual_split_diagonal_chiral_original
#print axioms actual_split_diagonal_residue
#print axioms actual_split_diagonal_double_residue
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
