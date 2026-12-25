import AdS4CFT3.TwistedABJMActualSplitInteriorSlopeLower
/-! # Uniform angular dissipation across the strictly unequal doublets

Individual chiral terms can lose their numerator gap at a wall.
Their *sum* has no such loss when both natural endpoints are strictly
inside (-π/2,π/2). The two true numerators add to
(sin a+sin b) cosh t, giving a strictly positive exponential radial
floor with no microscopic margin or spacing premise.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set

def actualSplitUniformSlopeFloor(a b:ℝ):ℝ:=
  Real.cos (max a b)*(Real.sin a+Real.sin b)/(8*Real.pi)

theorem actual_split_uniform_slope_floor_pos{a b:ℝ}(P:actualSplitNaturalParameters a b)
    (A:a<Real.pi/2)(B:b<Real.pi/2):0<actualSplitUniformSlopeFloor a b:=by
  have C:0<Real.cos (max a b):=Real.cos_pos_of_mem_Ioo
    ⟨by linarith [P.1,le_max_left a b,Real.pi_pos],max_lt A B⟩
  have S:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [Real.pi_pos])
  have T:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [Real.pi_pos])
  unfold actualSplitUniformSlopeFloor
  positivity

theorem actual_split_uniform_slope_exp_floor{a b α:ℝ}(P:actualSplitNaturalParameters a b)
    (A:a<Real.pi/2)(B:b<Real.pi/2)(V:α∈actualSplitAllowedAngles a b)(t:ℝ):
    actualSplitUniformSlopeFloor a b*Real.exp (-|t|)≤actualSplitPhysicalSlopeWeight a b α t:=by
  let s:=actualFixedAngleLogPoint α t
  let C:=Real.cosh t
  let M:=max a b
  have Sr:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have Si:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  have S:= (actual_split_allowed_angle_strip a b t α).mpr V
  have TR:=actual_split_natural_trig a b P s S
  rw [Si] at TR
  have SA:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [Real.pi_pos])
  have SB:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [Real.pi_pos])
  have C0:0<C:=Real.cosh_pos t
  have C1:1≤C:=Real.one_le_cosh t
  have m0:0≤M:=le_trans P.1.le (le_max_left _ _)
  have m1:M≤Real.pi:=by unfold M; exact (max_lt A B).le.trans (by linarith [Real.pi_pos])
  have am:|α|≤M:=abs_le.mpr
    ⟨by linarith [V.1,le_max_right a b],V.2.le.trans (le_max_left _ _)⟩
  have Cos:Real.cos M≤Real.cos α:=by
    calc
      _≤Real.cos |α|:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) m1 am
      _=_:=Real.cos_abs α
  have Cos0:0≤Real.cos M:=(Real.cos_pos_of_mem_Ioo
    (show M∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos,m0],max_lt A B⟩)).le
  let n:=Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))
  let d:=Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ))
  let U:=Real.cos α*(Real.sin α+Real.sin b*C)
  let L:=Real.cos α*(Real.sin a*C-Real.sin α)
  have n0:0<n:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).1
  have d0:0<d:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).2
  have n1:n≤4*C^2:=by simpa only [n,Sr,C] using actual_split_sinh_shift_normSq_upper s b
  have d1:d≤4*C^2:=by
    simpa only [d,sub_eq_add_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,Sr,C] using
      actual_split_sinh_shift_normSq_upper s (-a)
  have U0:0≤U:=by
    unfold U
    apply mul_nonneg TR.1.le
    nlinarith [mul_le_mul_of_nonneg_left C1 SB.le]
  have L0:0≤L:=by
    unfold L
    apply mul_nonneg TR.1.le
    nlinarith [mul_le_mul_of_nonneg_left C1 SA.le]
  have c4:0<4*C^2:=by positivity
  have Nu:U/(4*C^2)≤U/n:=div_le_div_of_nonneg_left U0 n0 n1
  have De:L/(4*C^2)≤L/d:=div_le_div_of_nonneg_left L0 d0 d1
  have Gap:Real.cos α*(Real.sin a+Real.sin b)/(4*C)≤ -(actualSplitNaturalSlope a b s).im:=by
    unfold actualSplitNaturalSlope
    rw [Complex.sub_im,actual_split_natural_slope_numerator_im a b P s S,
      actual_split_natural_slope_denominator_im a b P s S,Si,Sr]
    rw [neg_mul]
    change _≤ -((-U)/n-L/d)
    rw [neg_div]
    have Eq:(U+L)/(4*C^2)=Real.cos α*(Real.sin a+Real.sin b)/(4*C):=by
      unfold U L
      field_simp [C0.ne']
      ring
    rw [←Eq,add_div]
    linarith only [Nu,De]
  have Cexp:C≤Real.exp |t|:=by
    have Eq:C=Real.cosh |t|:=by
      unfold C
      rcases le_total 0 t with H|H
      · rw [abs_of_nonneg H]
      · rw [abs_of_nonpos H,Real.cosh_neg]
    rw [Eq]
    exact actual_split_cosh_le_exp (abs_nonneg _)
  have K:Real.cos M*(Real.sin a+Real.sin b)/(4*Real.exp |t|)≤
      Real.cos α*(Real.sin a+Real.sin b)/(4*C):=by
    calc
      _≤Real.cos M*(Real.sin a+Real.sin b)/(4*C):=
        div_le_div_of_nonneg_left (mul_nonneg Cos0 (add_nonneg SA.le SB.le))
          (by positivity) (mul_le_mul_of_nonneg_left Cexp (by norm_num))
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Cos (add_nonneg SA.le SB.le))
        (by positivity)
  have Z:=div_le_div_of_nonneg_right (K.trans Gap) (by positivity:0≤2*Real.pi)
  unfold actualSplitUniformSlopeFloor actualSplitPhysicalSlopeWeight
  change Real.cos M*(Real.sin a+Real.sin b)/(8*Real.pi)*Real.exp (-|t|)≤_
  rw [Real.exp_neg]
  convert Z using 1 <;>field_simp <;>ring

#print axioms actual_split_uniform_slope_exp_floor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
