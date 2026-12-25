import AdS4CFT3.TwistedABJMActualSplitPhysicalTriangleMixture
/-!
# Fixed interior split occupancy slope has a global exponential floor

At the strict comparison angle alpha (in particular the physical
mean -d), the actual aggregate imaginary slope controls an
exponential radial interaction from below, uniformly for all real
nonnegative radial distances. No analogous positive constant is
asserted uniformly up to the angular walls themselves.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
variable {a b α:ℝ}

lemma actual_split_sinh_norm_le_cosh (s:ℂ):‖Complex.sinh s‖≤Real.cosh s.re:=by
  have E:‖Complex.sinh s‖^2=Real.sinh s.re^2+Real.sin s.im^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,(actual_split_sinh_parts s).1,
      (actual_split_sinh_parts s).2]
    calc
      _=Real.sinh s.re^2*(Real.sin s.im^2+Real.cos s.im^2)+
          (Real.cosh s.re^2-Real.sinh s.re^2)*Real.sin s.im^2:=by ring
      _=_:=by rw [Real.sin_sq_add_cos_sq,Real.cosh_sq_sub_sinh_sq];ring
  nlinarith [norm_nonneg (Complex.sinh s),Real.cosh_pos s.re,
    Real.cosh_sq_sub_sinh_sq s.re,Real.sin_sq_add_cos_sq s.im,sq_nonneg (Real.cos s.im)]

lemma actual_split_sinh_shift_normSq_upper (s:ℂ) (b:ℝ):
    Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))≤4*Real.cosh s.re^2:=by
  have C:‖Complex.sinh s+I*(Real.sin b:ℂ)‖≤2*Real.cosh s.re:=by
    calc
      _≤‖Complex.sinh s‖+‖I*(Real.sin b:ℂ)‖:=norm_add_le _ _
      _≤Real.cosh s.re+1:=by
        apply add_le_add (actual_split_sinh_norm_le_cosh s)
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
        exact Real.abs_sin_le_one b
      _≤_:=by linarith [Real.one_le_cosh s.re]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (Complex.sinh s+I*(Real.sin b:ℂ)),Real.cosh_pos s.re]

def actualSplitInteriorSlopeFloor(b α:ℝ):ℝ:=
  Real.cos α*min (Real.sin b) (Real.sin b+Real.sin α)/(8*Real.pi)

theorem actual_split_interior_slope_floor_pos(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    0<actualSplitInteriorSlopeFloor b α:=by
  let s:=actualFixedAngleLogPoint α 0
  have H:=actual_split_natural_trig a b P s ((actual_split_allowed_angle_strip a b 0 α).mpr A)
  change 0<Real.cos s.im∧ -Real.sin b<Real.sin s.im∧_ at H
  have E:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  rw [E] at H
  have B:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  unfold actualSplitInteriorSlopeFloor
  exact div_pos (mul_pos H.1 (lt_min B (by linarith [H.2.1]))) (by positivity)

lemma actual_split_cosh_le_exp {t:ℝ}(T:0≤t):Real.cosh t≤Real.exp t:=by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -t≤t by linarith)]

theorem actual_split_interior_slope_exp_floor(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitInteriorSlopeFloor b α*Real.exp (-t)≤actualSplitPhysicalSlopeWeight a b α t:=by
  let s:=actualFixedAngleLogPoint α t
  let c:=min (Real.sin b) (Real.sin b+Real.sin α)
  let C:=Real.cosh t
  have Sr:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have Si:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  have S:= (actual_split_allowed_angle_strip a b t α).mpr A
  have TR:=actual_split_natural_trig a b P s S
  rw [Si] at TR
  have B:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have AA:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have c0:0<c:=lt_min B (by linarith [TR.2.1])
  have C0:0<C:=Real.cosh_pos t
  have C1:1≤C:=Real.one_le_cosh t
  have Num:c*C≤Real.sin α+Real.sin b*C:=by
    by_cases X:0≤Real.sin α
    · have E:=mul_le_mul_of_nonneg_right (min_le_left (Real.sin b) (Real.sin b+Real.sin α)) C0.le
      linarith
    · have E:=mul_le_mul_of_nonneg_right (min_le_right (Real.sin b) (Real.sin b+Real.sin α)) C0.le
      have F:Real.sin α*C≤Real.sin α:=by
        simpa using mul_le_mul_of_nonpos_left C1 (le_of_not_ge X)
      linarith [show c*C≤_ from E]
  have N0:0<Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ)):=
    Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).1
  have D0:0<Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ)):=
    Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).2
  have UB:Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))≤4*C^2:=by
    simpa only [Sr,C] using actual_split_sinh_shift_normSq_upper s b
  have F:Real.cos α*c/(4*C)≤
      Real.cos α*(Real.sin α+Real.sin b*C)/Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ)):=by
    apply (le_div_iff₀ N0).mpr
    calc
      _≤(Real.cos α*c/(4*C))*(4*C^2):=
        mul_le_mul_of_nonneg_left UB (div_nonneg (mul_nonneg TR.1.le c0.le) (mul_nonneg (by norm_num) C0.le))
      _=Real.cos α*c*C:=by field_simp [C0.ne'] <;>ring
      _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left Num TR.1.le
  have G:Real.cos α*c/(4*C)≤ -(actualSplitNaturalSlope a b s).im:=by
    unfold actualSplitNaturalSlope
    rw [Complex.sub_im,actual_split_natural_slope_numerator_im a b P s S,
      actual_split_natural_slope_denominator_im a b P s S,Si,Sr]
    change _≤ -(-Real.cos α*(Real.sin α+Real.sin b*C)/_-
      Real.cos α*(Real.sin a*C-Real.sin α)/_)
    have J:0≤Real.cos α*(Real.sin a*C-Real.sin α)/Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ)):=by
      apply div_nonneg _ D0.le
      apply mul_nonneg TR.1.le
      nlinarith [mul_le_mul_of_nonneg_left C1 AA.le]
    have E: -(-Real.cos α*(Real.sin α+Real.sin b*C)/Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))-
      Real.cos α*(Real.sin a*C-Real.sin α)/Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ)))=
      Real.cos α*(Real.sin α+Real.sin b*C)/Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))+
      Real.cos α*(Real.sin a*C-Real.sin α)/Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ)):=by ring
    rw [E]
    exact F.trans (le_add_of_nonneg_right J)
  have H:Real.cos α*c/(4*Real.exp t)≤Real.cos α*c/(4*C):=
    div_le_div_of_nonneg_left (mul_nonneg TR.1.le c0.le) (mul_pos (by norm_num) C0)
      (mul_le_mul_of_nonneg_left (actual_split_cosh_le_exp T) (by norm_num))
  have Z:=div_le_div_of_nonneg_right (H.trans G) (by positivity:0≤2*Real.pi)
  unfold actualSplitInteriorSlopeFloor actualSplitPhysicalSlopeWeight
  change Real.cos α*c/(8*Real.pi)*Real.exp (-t)≤_
  rw [Real.exp_neg]
  convert Z using 1 <;> field_simp <;> ring

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
