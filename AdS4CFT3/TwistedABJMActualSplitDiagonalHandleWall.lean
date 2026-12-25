import AdS4CFT3.TwistedABJMActualSplitDiagonalHandleResidue
/-!
# The actual double Jacobian wall residue

After factoring the single diagonal dissipation weight from the
determinant, the two powers of that factor in the original handle
combine with the four diagonal chiral letters. Their product is
exactly 16 cos(v)^2 exp(|R|) (1+exp(-|R|))^2. This identifies
the strict-split wall term without treating any original determinant
as negligible, and exhibits the different behavior at collapsed
doublets. In the fully equal centered doublet the local product
is identically 64 at every physical angle.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set

def actualSplitDoubleWallResidue(a b v:ℝ):ℝ:=
  (2*actualSplitDiagonalDiss a b v)^2*actualSplitDiagonalChiral a b v

theorem actual_split_double_wall_self_force(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    actualSplitDoubleWallResidue a b v=
      16*Real.cos v^2*Real.exp |actualSplitRealMatter a b 0 v| *
        (1+Real.exp (-|actualSplitRealMatter a b 0 v|))^2:=by
  let U:=Real.sin a-Real.sin v
  let L:=Real.sin b+Real.sin v
  let R:=actualSplitRealMatter a b 0 v
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  have U0:0<U:=by dsimp [U];linarith [T.2.2]
  have L0:0<L:=by dsimp [L];linarith [T.2.1]
  have E:Real.exp R=L/U:=by
    unfold R
    rw [actual_split_natural_self_real_formula a b P v V]
    exact Real.exp_log (div_pos L0 U0)
  have F:Real.exp (-R)=U/L:=by rw [Real.exp_neg,E,inv_div]
  unfold actualSplitDoubleWallResidue
  rw [actual_split_diagonal_double_residue a b v P V]
  change 16*(Real.sin a+Real.sin b)^2*Real.cos v^2/(U*L)=
    16*Real.cos v^2*Real.exp |R| *(1+Real.exp (-|R|))^2
  rw [show Real.sin a+Real.sin b=U+L by dsimp [U,L];ring]
  rcases le_total 0 R with H|H
  · rw [abs_of_nonneg H,E,F]
    field_simp [U0.ne',L0.ne'] <;> ring
  · rw [abs_of_nonpos H,neg_neg,E,F]
    field_simp [U0.ne',L0.ne'] <;> ring

theorem actual_split_double_wall_log(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    Real.log (actualSplitDoubleWallResidue a b v)=
      |actualSplitRealMatter a b 0 v|+2*Real.log (Real.cos v)+
      (Real.log 16+2*Real.log (1+Real.exp (-|actualSplitRealMatter a b 0 v|))) :=by
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  rw [actual_split_double_wall_self_force a b v P V]
  have C0:0<16*Real.cos v^2:=mul_pos (by norm_num) (pow_pos T.1 _)
  have E0:0<1+Real.exp (-|actualSplitRealMatter a b 0 v|):=by positivity
  rw [Real.log_mul (mul_pos C0 (Real.exp_pos _)).ne' (pow_ne_zero _ E0.ne'),
    Real.log_mul C0.ne' (Real.exp_ne_zero _),
    Real.log_mul (by norm_num) (pow_ne_zero _ T.1.ne'),Real.log_pow,Real.log_exp,Real.log_pow]
  ring

theorem actual_split_double_wall_bounded_correction(a b v:ℝ)
    (P:actualSplitNaturalParameters a b)(V:v∈actualSplitAllowedAngles a b):
    Real.log 16≤Real.log (actualSplitDoubleWallResidue a b v)-
      |actualSplitRealMatter a b 0 v| - 2*Real.log (Real.cos v) ∧
    Real.log (actualSplitDoubleWallResidue a b v)-
      |actualSplitRealMatter a b 0 v| - 2*Real.log (Real.cos v)≤Real.log 16+2*Real.log 2:=by
  rw [actual_split_double_wall_log a b v P V]
  have E:Real.exp (-|actualSplitRealMatter a b 0 v|)≤1:=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have L:0≤Real.log (1+Real.exp (-|actualSplitRealMatter a b 0 v|)):=
    Real.log_nonneg (by linarith [Real.exp_pos (-|actualSplitRealMatter a b 0 v|)])
  have U:=Real.log_le_log (show 0<1+Real.exp (-|actualSplitRealMatter a b 0 v|) by positivity)
    (show 1+Real.exp (-|actualSplitRealMatter a b 0 v|)≤2 by linarith)
  constructor <;> linarith

theorem actual_split_double_wall_strict_correction(a b:ℝ)
    (P:actualSplitNaturalParameters a b)(A:a<Real.pi/2)(B:b<Real.pi/2):
    ∃C:ℝ,0≤C∧∀v∈actualSplitAllowedAngles a b,
      abs (Real.log (actualSplitDoubleWallResidue a b v) - abs (actualSplitRealMatter a b 0 v)) ≤ C:=by
  let η:=max a b
  have η0:0<η:=P.1.trans_le (le_max_left ..)
  have η1:η<Real.pi/2:=max_lt A B
  have ηC:0<Real.cos η:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],η1⟩
  let C:=max |Real.log 16+2*Real.log (Real.cos η)| |Real.log 16+2*Real.log 2|
  refine ⟨C,(abs_nonneg _).trans (le_max_left ..),?_⟩
  intro v V
  have H:|v|≤η:=abs_le.mpr ⟨by linarith [V.1,show b≤η from le_max_right ..],V.2.le.trans (le_max_left ..)⟩
  have CV:Real.cos η≤Real.cos v:=by
    rw [←Real.cos_abs v]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) H
  have L:=Real.log_le_log ηC CV
  have U:=Real.log_nonpos (ηC.trans_le CV).le (Real.cos_le_one v)
  obtain ⟨D,E⟩:=actual_split_double_wall_bounded_correction a b v P V
  apply abs_le.mpr
  constructor
  · have M: -C≤Real.log 16+2*Real.log (Real.cos η):=
      (neg_le_neg (le_max_left ..)).trans (neg_abs_le _)
    linarith
  · have M:Real.log 16+2*Real.log 2≤C:=(le_abs_self _).trans (le_max_right ..)
    linarith

theorem actual_split_double_wall_fully_collapsed(v:ℝ)
    (V:v∈actualSplitAllowedAngles (Real.pi/2) (Real.pi/2)):
    actualSplitDoubleWallResidue (Real.pi/2) (Real.pi/2) v=64:=by
  have P:actualSplitNaturalParameters (Real.pi/2) (Real.pi/2):=
    ⟨by positivity,le_rfl,by positivity,le_rfl⟩
  have T:=actual_split_natural_trig (Real.pi/2) (Real.pi/2) P
    (actualFixedAngleLogPoint v 0) ((actual_split_allowed_angle_strip _ _ 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI,Real.sin_pi_div_two] at T
  have A:0<1-Real.sin v:=by linarith [T.2.2]
  have B:0<1+Real.sin v:=by linarith [T.2.1]
  unfold actualSplitDoubleWallResidue
  rw [actual_split_diagonal_double_residue _ _ v P V,Real.sin_pi_div_two]
  field_simp [A.ne',B.ne']
  nlinarith [Real.sin_sq_add_cos_sq v]

#print axioms actual_split_double_wall_log
#print axioms actual_split_double_wall_strict_correction
#print axioms actual_split_double_wall_fully_collapsed
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
