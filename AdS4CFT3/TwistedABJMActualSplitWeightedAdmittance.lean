import AdS4CFT3.TwistedABJMActualSplitWeightedDissipation
/-!
# Local actual paired slope admittance at fixed physical split

The exact aggregate tangent slope has the cancellation of its
two quotients: at large radial difference it decays exponentially
even if an angular wall distance is tiny. Combined with the
local wall row bound and actual positive dissipative edge floor,
the reference-row admittance is at most N C exp(8|R_ii|).
Only one row will enter the weighted inverse.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

lemma actual_cosh_exp_abs_lower(t:ℝ):Real.exp |t|≤2*Real.cosh t:=by
  rw [Real.cosh_eq]
  by_cases H:0≤t
  · rw [abs_of_nonneg H];linarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos (le_of_not_ge H)];linarith [Real.exp_pos t]

theorem actual_split_slope_far_exp(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (s:ℂ)(S:actualSplitNaturalStrip A B s)(H:2≤Real.cosh s.re):
    ‖actualSplitNaturalSlope A B s‖≤
      8*(Real.sin A+Real.sin B)*Real.exp (-|s.re|):=by
  let C:=Real.cosh s.re
  let Q:=Real.sin A+Real.sin B
  have C0:0<C:=Real.cosh_pos _
  have Q0:0<Q:=by
    unfold Q
    exact add_pos (Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos]))
  have TR:=actual_split_natural_trig A B P s S
  have U:0<Real.sin A-Real.sin s.im:=by linarith [TR.2.2]
  have L:0<Real.sin B+Real.sin s.im:=by linarith [TR.2.1]
  have D: C/2≤‖Complex.sinh s-I*(Real.sin A:ℂ)‖:=by
    have E:=(actual_split_wall_den_norm_lower A s U).2
    change C-1≤_ at E
    change 2≤C at H
    linarith
  have M: C/2≤‖Complex.sinh s+I*(Real.sin B:ℂ)‖:=by
    have E:=(actual_split_wall_den_norm_lower B (-s)
      (by simpa only [Complex.neg_im,Real.sin_neg,sub_neg_eq_add] using L)).2
    rw [Complex.neg_re,Real.cosh_neg,Complex.sinh_neg,
      show -Complex.sinh s-I*(Real.sin B:ℂ)= -(Complex.sinh s+I*(Real.sin B:ℂ)) by ring,norm_neg] at E
    change C-1≤_ at E
    change 2≤C at H
    linarith
  have F:=actual_split_natural_factor_nonzero A B P s S
  have E:actualSplitNaturalSlope A B s=
      (Complex.cosh s*(-I*(Q:ℂ)))/((Complex.sinh s+I*(Real.sin B:ℂ))*
        (Complex.sinh s-I*(Real.sin A:ℂ))):=by
    unfold actualSplitNaturalSlope Q
    rw [Complex.ofReal_add]
    rw [div_sub_div (Complex.cosh s) (Complex.cosh s) F.1 F.2]
    congr 1
    ring
  rw [E]
  simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q0]
  calc
    _≤(C*Q)/(C/2*(C/2)):=by
      have Z: C/2*(C/2)≤‖Complex.sinh s+I*(Real.sin B:ℂ)‖*
          ‖Complex.sinh s-I*(Real.sin A:ℂ)‖:=
        mul_le_mul M D (by positivity) (norm_nonneg _)
      exact div_le_div₀ (mul_nonneg C0.le Q0.le)
        (mul_le_mul_of_nonneg_right (actual_split_cosh_norm_le_cosh s) Q0.le)
        (by positivity) Z
    _=4*Q/C:=by field_simp [C0.ne'];ring
    _≤8*Q*Real.exp (-|s.re|):=by
      have H':Real.exp |s.re|≤2*C:=actual_cosh_exp_abs_lower s.re
      have Y:0<Real.exp |s.re|:=Real.exp_pos _
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_div_iff₀ C0 Y).mpr
      nlinarith [mul_le_mul_of_nonneg_left H' (show 0≤4*Q by positivity)]

def actualSplitSlopeDecayConstant(A B:ℝ):ℝ:=
  4*actualSplitSlopeWallConstant A B+8*(Real.sin A+Real.sin B)

theorem actual_split_slope_decay_constant_pos(A B:ℝ)(P:actualSplitNaturalParameters A B):
    0<actualSplitSlopeDecayConstant A B:=by
  have A0:0<Real.sin A:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B0:0<Real.sin B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have C0:0<actualSplitSlopeWallConstant A B:=by unfold actualSplitSlopeWallConstant;positivity
  unfold actualSplitSlopeDecayConstant
  positivity

theorem actual_split_paired_slope_exp_decay(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    ‖actualSplitPairedSlope A B x δ i j‖≤actualSplitSlopeDecayConstant A B*
      Real.exp (2*|actualSplitSelfForce A B δ i|)*Real.exp (-|x j-x i|):=by
  let s:=actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)
  let r:=|actualSplitSelfForce A B δ i|
  let Q:=Real.sin A+Real.sin B
  have A0:0<Real.sin A:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B0:0<Real.sin B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have C0:0<actualSplitSlopeWallConstant A B:=by unfold actualSplitSlopeWallConstant;positivity
  have Q0:0<Q:=by unfold Q;positivity
  have Sr:s.re=x j-x i:=by simp [s,actualFixedAngleLogPoint,actualPairedRadialDiff,Complex.mul_re]
  have S:actualSplitNaturalStrip A B s:=
    (actual_split_allowed_angle_strip A B _ _).mpr
      (actual_split_paired_angle_allowed_avg A B δ OK i j)
  have X:1≤Real.exp (2*r):=by simpa using Real.exp_le_exp.mpr (show 0≤2*r by unfold r;positivity)
  by_cases H:2≤Real.cosh s.re
  · have F:=actual_split_slope_far_exp A B P s S H
    rw [Sr] at F
    apply F.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    change 8*Q≤(4*actualSplitSlopeWallConstant A B+8*Q)*Real.exp (2*r)
    nlinarith [mul_le_mul_of_nonneg_left X (show 0≤8*Q by positivity),
      mul_nonneg C0.le (Real.exp_pos (2*r)).le]
  · have E:Real.exp |s.re|≤4:=by linarith [actual_cosh_exp_abs_lower s.re]
    have Z:1≤4*Real.exp (-|s.re|):=by
      rw [Real.exp_neg,←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    rw [Sr] at Z
    have F:=actual_split_paired_slope_self_upper A B P x δ OK i j
    apply F.trans
    change actualSplitSlopeWallConstant A B*Real.exp (2*r)≤
      (4*actualSplitSlopeWallConstant A B+8*Q)*Real.exp (2*r)*Real.exp (-|x j-x i|)
    have T:=mul_le_mul_of_nonneg_left Z (show 0≤actualSplitSlopeWallConstant A B*Real.exp (2*r) by positivity)
    nlinarith [mul_nonneg (show 0≤Q*Real.exp (2*r) by positivity) (Real.exp_pos (-|x j-x i|)).le]

def actualSplitAdmittanceConstant(A B:ℝ):ℝ:=(actualSplitSlopeDecayConstant A B)^2/actualSplitDissFloor A B

theorem actual_split_paired_admittance_row(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    ‖actualSplitPairedSlope A B x δ i j‖^2/pairedEdgeD (actualSplitPairedSlope A B x δ) i j≤
      actualSplitAdmittanceConstant A B*Real.exp (8*|actualSplitSelfForce A B δ i|)*
        Real.exp (-|x j-x i|):=by
  let r:=|actualSplitSelfForce A B δ i|
  let t:=|x j-x i|
  let C:=actualSplitSlopeDecayConstant A B
  let D:=actualSplitDissFloor A B
  have C0:=actual_split_slope_decay_constant_pos A B P
  have D0:=actual_split_diss_floor_pos A B P
  have F:=actual_split_paired_slope_exp_decay A B P x δ OK i j
  have E:=actual_split_paired_weighted_D_row A B P x δ OK i j
  have Dp:0<pairedEdgeD (actualSplitPairedSlope A B x δ) i j:=
    (show 0<D*Real.exp (-4*r)*Real.exp (-t) by positivity).trans_le E
  have F2:=pow_le_pow_left₀ (norm_nonneg _) F 2
  calc
    _≤(C*Real.exp (2*r)*Real.exp (-t))^2/(D*Real.exp (-4*r)*Real.exp (-t)):=
      div_le_div₀ (sq_nonneg _) F2 (by positivity) E
    _=_:=by
      change (C*Real.exp (2*r)*Real.exp (-t))^2/(D*Real.exp (-4*r)*Real.exp (-t))=
        C^2/D*Real.exp (8*r)*Real.exp (-t)
      rw [show 8*r=2*r+2*r+4*r by ring,Real.exp_add,Real.exp_add,
        show -4*r= -(4*r) by ring,Real.exp_neg]
      field_simp [D0.ne',ne_of_gt (Real.exp_pos _)]
      ring_nf
      rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
