import AdS4CFT3.TwistedABJMActualSplitWallSlopeUpper
import AdS4CFT3.TwistedABJMActualSplitPairedJacobian
import AdS4CFT3.TwistedABJMActualSplitWallForceScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# Actual paired angular wall slopes controlled by one self force

A paired average angle cannot be closer to either wall than half
one of its two endpoint distances. The sine gap has a uniform
quadratic lower bound on [-pi/2,pi/2], including the degenerate
endpoint where cos vanishes. The exact self logarithm gives
inverse sine gap bounds in terms of exp(|self force|). Thus every
entry of row i has norm ≤ C exp(2|R_ii|), without any premise of
uniform microscopic radial separation or a uniform wall clearance.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
variable {N:ℕ}

lemma actual_sin_gap_quadratic {a x:ℝ}(aL:-(Real.pi/2)≤a)(aU:a≤Real.pi/2)
    (xL:-(Real.pi/2)≤x)(xa:x≤a):
    2*((a-x)/Real.pi)^2≤Real.sin a-Real.sin x:=by
  let h:ℝ:=(a-x)/2
  let m:ℝ:=(a+x)/2
  have h0:0≤h:=by dsimp [h];linarith
  have h1:h≤Real.pi/2:=by dsimp [h];linarith
  have M:|m|≤Real.pi/2-h:=by
    apply abs_le.mpr
    dsimp [m,h]
    constructor <;>linarith
  have C:Real.sin h≤Real.cos m:=by
    calc
      _=Real.cos (Real.pi/2-h):=(Real.cos_pi_div_two_sub h).symm
      _≤Real.cos |m|:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg m) (by linarith [Real.pi_pos]) M
      _=Real.cos m:=Real.cos_abs m
  have E:(a-x)/Real.pi≤Real.sin h:=by
    have Z:=Real.mul_le_sin h0 h1
    convert Z using 1 <;> dsimp [h] <;> ring
  have Z:0≤(a-x)/Real.pi:=div_nonneg (sub_nonneg.mpr xa) Real.pi_pos.le
  have Sin:0≤Real.sin h:=Z.trans E
  rw [Real.sin_sub_sin]
  change _≤2*Real.sin h*Real.cos m
  have F:=mul_le_mul E (E.trans C) (by positivity:0≤(a-x)/Real.pi) Sin
  nlinarith

lemma actual_avg_wall_gap_sq {a x y:ℝ}(aL:-(Real.pi/2)≤a)(aU:a≤Real.pi/2)
    (xL:-(Real.pi/2)≤x)(xa:x≤a)(yL:-(Real.pi/2)≤y)(ya:y≤a):
    (Real.sin a-Real.sin x)^2/(2*Real.pi^2)≤Real.sin a-Real.sin ((x+y)/2):=by
  have M:=actual_sin_gap_quadratic aL aU (show -(Real.pi/2)≤(x+y)/2 by linarith)
    (show (x+y)/2≤a by linarith)
  have G:=Real.abs_sin_sub_sin_le a x
  rw [abs_of_nonneg (sub_nonneg.mpr xa)] at G
  have Z:|Real.sin a-Real.sin x|≤2*(a-(x+y)/2):=by linarith
  have E:=mul_le_mul Z Z (abs_nonneg _) (by linarith :0≤2*(a-(x+y)/2))
  rw [←pow_two,sq_abs,←pow_two] at E
  apply (div_le_iff₀ (by positivity:0<2*Real.pi^2)).mpr
  have H:=mul_le_mul_of_nonneg_right M (show 0≤2*Real.pi^2 by positivity)
  have F:2*((a-(x+y)/2)/Real.pi)^2*(2*Real.pi^2)=
      (2*(a-(x+y)/2))^2:=by field_simp [Real.pi_ne_zero] <;>ring
  rw [F] at H
  exact E.trans H

lemma actual_split_self_inverse_gaps(a b v:ℝ)(P:actualSplitNaturalParameters a b)
    (V:v∈actualSplitAllowedAngles a b):
    1/(Real.sin a-Real.sin v)≤(2/(Real.sin a+Real.sin b))*Real.exp |actualSplitRealMatter a b 0 v| ∧
    1/(Real.sin b+Real.sin v)≤(2/(Real.sin a+Real.sin b))*Real.exp |actualSplitRealMatter a b 0 v|:=by
  let U:=Real.sin a-Real.sin v
  let L:=Real.sin b+Real.sin v
  let Q:=Real.sin a+Real.sin b
  let R:=actualSplitRealMatter a b 0 v
  have TR:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have W:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [W] at TR
  have U0:0<U:=by dsimp [U];linarith [TR.2.2]
  have L0:0<L:=by dsimp [L];linarith [TR.2.1]
  have S:U+L=Q:=by dsimp [U,L,Q];ring
  have Q0:0<Q:=S ▸ add_pos U0 L0
  have ER:Real.exp R=L/U:=by
    unfold R
    rw [actual_split_natural_self_real_formula a b P v V]
    exact Real.exp_log (div_pos L0 U0)
  have EN:Real.exp (-R)=U/L:=by
    rw [Real.exp_neg,ER,inv_div]
  have I1:1/U=(1+Real.exp R)/Q:=by
    rw [ER,←S]
    field_simp [U0.ne',(add_pos U0 L0).ne'] <;>ring
  have I2:1/L=(1+Real.exp (-R))/Q:=by
    rw [EN,←S]
    field_simp [L0.ne',(add_pos U0 L0).ne'] <;>ring
  have H:1≤Real.exp |R|:=by simpa using Real.exp_le_exp.mpr (abs_nonneg R)
  change 1/U≤(2/Q)*Real.exp |R| ∧ 1/L≤(2/Q)*Real.exp |R|
  rw [I1,I2]
  constructor
  · apply (div_le_iff₀ Q0).mpr
    have E:=Real.exp_le_exp.mpr (le_abs_self R)
    have F:(2/Q)*Real.exp |R| *Q=2*Real.exp |R|:=by field_simp [Q0.ne']
    rw [F]
    linarith
  · apply (div_le_iff₀ Q0).mpr
    have E:=Real.exp_le_exp.mpr (neg_le_abs R)
    have F:(2/Q)*Real.exp |R| *Q=2*Real.exp |R|:=by field_simp [Q0.ne']
    rw [F]
    linarith

def actualSplitSlopeWallConstant(A B:ℝ):ℝ:=64*Real.pi^2/(Real.sin A+Real.sin B)^2

theorem actual_split_paired_slope_self_upper(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    ‖actualSplitPairedSlope A B x δ i j‖≤actualSplitSlopeWallConstant A B*
      Real.exp (2*|actualSplitSelfForce A B δ i|):=by
  let α:=actualPairedAngleAvg δ i j
  let U:=Real.sin A-Real.sin (δ i)
  let L:=Real.sin B+Real.sin (δ i)
  let Q:=Real.sin A+Real.sin B
  let R:=actualSplitSelfForce A B δ i
  have AA:α∈actualSplitAllowedAngles A B:=actual_split_paired_angle_allowed_avg A B δ OK i j
  have S:= (actual_split_allowed_angle_strip A B (actualPairedRadialDiff x i j) α).mpr AA
  have TR:=actual_split_natural_trig A B P _ S
  have I:(actualFixedAngleLogPoint α (actualPairedRadialDiff x i j)).im=α:=by
    simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [I] at TR
  have U0:0<Real.sin A-Real.sin α:=by linarith [TR.2.2]
  have L0:0<Real.sin B+Real.sin α:=by linarith [TR.2.1]
  have UG:U^2/(2*Real.pi^2)≤Real.sin A-Real.sin α:=by
    unfold U α actualPairedAngleAvg
    exact actual_avg_wall_gap_sq (by linarith [P.1,Real.pi_pos]) P.2.1
      (by linarith [(OK i).1,P.2.2.2]) (OK i).2.le
      (by linarith [(OK j).1,P.2.2.2]) (OK j).2.le
  have LG:L^2/(2*Real.pi^2)≤Real.sin B+Real.sin α:=by
    have H:=actual_avg_wall_gap_sq (a:=B) (x:= -(δ i)) (y:= -(δ j))
      (by linarith [P.2.2.1,Real.pi_pos]) P.2.2.2
      (by linarith [(OK i).2,P.2.1]) (by linarith [(OK i).1])
      (by linarith [(OK j).2,P.2.1]) (by linarith [(OK j).1])
    rw [show (-(δ i)+ -(δ j))/2= -α by unfold α actualPairedAngleAvg;ring,
      Real.sin_neg,Real.sin_neg,sub_neg_eq_add,sub_neg_eq_add] at H
    exact H
  have TI:=actual_split_natural_trig A B P (actualFixedAngleLogPoint (δ i) 0)
    ((actual_split_allowed_angle_strip A B 0 (δ i)).mpr (OK i))
  have E:(actualFixedAngleLogPoint (δ i) 0).im=δ i:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [E] at TI
  have UI:0<U:=by dsimp [U];linarith [TI.2.2]
  have LI:0<L:=by dsimp [L];linarith [TI.2.1]
  have QQ:0<Q:=by
    have M:U+L=Q:=by dsimp [U,L,Q];ring
    rw [←M]; positivity
  have BI:=actual_split_self_inverse_gaps A B (δ i) P (OK i)
  change (1/U≤(2/Q)*Real.exp |R|)∧(1/L≤(2/Q)*Real.exp |R|) at BI
  have W1:4/(Real.sin A-Real.sin α)≤8*Real.pi^2*(1/U)^2:=by
    have Z:=div_le_div_of_nonneg_left (show (0:ℝ)≤4 by norm_num)
      (by positivity:0<U^2/(2*Real.pi^2)) UG
    convert Z using 1 <;>field_simp <;>ring
  have W2:4/(Real.sin B+Real.sin α)≤8*Real.pi^2*(1/L)^2:=by
    have Z:=div_le_div_of_nonneg_left (show (0:ℝ)≤4 by norm_num)
      (by positivity:0<L^2/(2*Real.pi^2)) LG
    convert Z using 1 <;>field_simp <;>ring
  have B1:=mul_le_mul BI.1 BI.1 (by positivity:0≤1/U) (by positivity:0≤(2/Q)*Real.exp |R|)
  have B2:=mul_le_mul BI.2 BI.2 (by positivity:0≤1/L) (by positivity:0≤(2/Q)*Real.exp |R|)
  have Z1:8*Real.pi^2*(1/U)^2≤8*Real.pi^2*((2/Q)*Real.exp |R|)^2:=by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left B1 (by positivity:0≤8*Real.pi^2)
  have Z2:8*Real.pi^2*(1/L)^2≤8*Real.pi^2*((2/Q)*Real.exp |R|)^2:=by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left B2 (by positivity:0≤8*Real.pi^2)
  unfold actualSplitPairedSlope
  have H:=actual_split_natural_slope_wall_upper A B P _ S
  rw [I] at H
  calc
    _≤4/(Real.sin A-Real.sin α)+4/(Real.sin B+Real.sin α):=H
    _≤8*Real.pi^2*((2/Q)*Real.exp |R|)^2+8*Real.pi^2*((2/Q)*Real.exp |R|)^2:=
      add_le_add (W1.trans Z1) (W2.trans Z2)
    _=_:=by rw [show 2*|R|=|R|+|R| by ring,Real.exp_add]; change _=64*Real.pi^2/Q^2*(Real.exp |R| *Real.exp |R|);ring

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
