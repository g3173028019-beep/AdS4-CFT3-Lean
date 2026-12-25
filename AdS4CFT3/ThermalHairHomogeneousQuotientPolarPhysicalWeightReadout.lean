import AdS4CFT3.ThermalHairHomogeneousCompactPhysicalWeightReadout

/-! # Exact physical polar UV weights from strict compact-coordinate weights

Use u=(R/r)² and the already verified true radial derivative
of the original compact profile. Uniform bounds on
φ/u^(11/16), u^(5/16)φ_u become actual areal bounds on
r^(11/8)φ and r^(3/8)r²φ_r. For the original quartic
potential the same weight on the true force rV′ follows.
These are the precise stronger physical weights required
by the polar UV cubic mixing estimates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Real
open scoped Topology

theorem physical_compact_power_conversion {R r e:ℝ} (Rp:0<R) (rp:0<r):
    r^e*(physicalArealCompactCoordinate R r)^(e/2)=R^e:=by
  unfold physicalArealCompactCoordinate
  rw [←Real.rpow_natCast_mul (div_pos Rp rp).le,show ((2:ℕ):ℝ)*(e/2)=e by push_cast;ring,Real.div_rpow Rp.le rp.le]
  field_simp [(Real.rpow_pos_of_pos rp e).ne'] <;> ring

theorem compact_polar_weighted_value_readout {R:ℝ→ℝ} {φ:ℝ→ℝ→ℝ} {s r:ℝ}
    (Rp:0<R s) (rr:R s<r):
    let u:=physicalArealCompactCoordinate (R s) r
    r^(11/8:ℝ)*(legacyCompactChart R φ) (s,r)=
      (R s)^(11/8:ℝ)*(φ s u/u^(11/16:ℝ)):=by
  dsimp only
  let u:=physicalArealCompactCoordinate (R s) r
  have rp:=Rp.trans rr
  have up:0<u:=(physicalArealCompact_mem Rp rr).1
  have Q:r^(11/8:ℝ)*u^(11/16:ℝ)=(R s)^(11/8:ℝ):=by
    have E:=physical_compact_power_conversion (e:=11/8) Rp rp
    rw [show (11/8:ℝ)/2=11/16 by norm_num] at E
    exact E
  change r^(11/8:ℝ)*φ s u=(R s)^(11/8:ℝ)*(φ s u/u^(11/16:ℝ))
  rw [←Q]
  field_simp [(Real.rpow_pos_of_pos up (11/16:ℝ)).ne'] <;> ring

theorem compact_polar_weighted_gradient_readout
    {R:ℝ→ℝ} {φ:ℝ→ℝ→ℝ} {s r:ℝ}
    (Rp:0<R s) (rr:R s<r)
    (D:DifferentiableAt ℝ (φ s) (physicalArealCompactCoordinate (R s) r)):
    let u:=physicalArealCompactCoordinate (R s) r
    r^(3/8:ℝ)*(r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r)=
      -2*(R s)^(11/8:ℝ)*(u^(5/16:ℝ)*deriv (φ s) u):=by
  dsimp only
  let u:=physicalArealCompactCoordinate (R s) r
  have rp:=Rp.trans rr
  have up:0<u:=(physicalArealCompact_mem Rp rr).1
  have Q:r^(3/8:ℝ)*u^(3/16:ℝ)=(R s)^(3/8:ℝ):=by
    have E:=physical_compact_power_conversion (e:=3/8) Rp rp
    rw [show (3/8:ℝ)/2=3/16 by norm_num] at E
    exact E
  have E:=compact_weighted_physical_gradient_readout Rp rr D
  rw [E]
  change r^(3/8:ℝ)*(-2*R s*Real.sqrt u*deriv (φ s) u)=_
  rw [Real.sqrt_eq_rpow,show u^(1/2:ℝ)=u^(3/16:ℝ)*u^(5/16:ℝ) by rw [←Real.rpow_add up];norm_num,
    show (R s)^(11/8:ℝ)=(R s)*(R s)^(3/8:ℝ) by
      calc
        _=(R s)^(1:ℝ)*(R s)^(3/8:ℝ):=by rw [←Real.rpow_add Rp];norm_num
        _=_:=by rw [Real.rpow_one]]
  rw [←Q]
  ring

theorem compact_polar_physical_uniform_weights
    {R:ℝ→ℝ} {φ:ℝ→ℝ→ℝ} {s h δ:ℝ} (hp:0≤h) (d0:0≤δ) (d1:δ≤1)
    (RL:1/2≤R s) (RH:R s≤2)
    (D:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (φ s) u)
    (value:∀u∈Ioo (0:ℝ) 1,|φ s u/u^(11/16:ℝ)|≤δ)
    (gradient:∀u∈Ioo (0:ℝ) 1,|u^(5/16:ℝ)*deriv (φ s) u|≤δ):
    ∀r>R s,
      |r^(11/8:ℝ)*(legacyCompactChart R φ) (s,r)|≤(2:ℝ)^(11/8:ℝ)*(9/4+h+2)*δ∧
      |r^(3/8:ℝ)*(r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r)|≤(2:ℝ)^(11/8:ℝ)*(9/4+h+2)*δ∧
      |r^(3/8:ℝ)*(r*qBFQuarticForce h ((legacyCompactChart R φ) (s,r)))|≤(2:ℝ)^(11/8:ℝ)*(9/4+h+2)*δ:=by
  intro r hr
  have Rp:0<R s:=by linarith
  have rp:=Rp.trans hr
  let u:=physicalArealCompactCoordinate (R s) r
  have U:u∈Ioo (0:ℝ) 1:=physicalArealCompact_mem Rp hr
  have S: (R s)^(11/8:ℝ)≤(2:ℝ)^(11/8:ℝ):=Real.rpow_le_rpow Rp.le RH (by norm_num)
  have Ru:0≤(R s)^(11/8:ℝ):=Real.rpow_nonneg Rp.le _
  have Bp:0≤(2:ℝ)^(11/8:ℝ):=Real.rpow_nonneg (by norm_num) _
  let φr:=(legacyCompactChart R φ) (s,r)
  have v:|r^(11/8:ℝ)*φr|≤(2:ℝ)^(11/8:ℝ)*δ:=by
    rw [compact_polar_weighted_value_readout Rp hr,abs_mul,abs_of_nonneg Ru]
    exact mul_le_mul S (value u U) (abs_nonneg _) Bp
  have pp:|r^(3/8:ℝ)*(r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r)|≤
      2*(2:ℝ)^(11/8:ℝ)*δ:=by
    rw [compact_polar_weighted_gradient_readout Rp hr (D u U),abs_mul,abs_mul,abs_neg,abs_of_nonneg Ru]
    norm_num
    have G:=gradient u U
    rw [abs_mul] at G
    exact mul_le_mul (mul_le_mul_of_nonneg_left S (by norm_num)) G (by positivity) (by positivity)
  have u1:u^(11/16:ℝ)≤1:=by
    simpa using Real.rpow_le_rpow U.1.le U.2.le (by norm_num:0≤(11/16:ℝ))
  have un:0<u^(11/16:ℝ):=Real.rpow_pos_of_pos U.1 _
  have psmall:|φr|≤1:=by
    change |φ s u|≤1
    have V:=value u U
    rw [abs_div,abs_of_pos un] at V
    have E:|φ s u|≤δ*u^(11/16:ℝ):=(div_le_iff₀ un).mp V
    exact E.trans ((mul_le_of_le_one_right d0 u1).trans d1)
  have φ2:φr^2≤1:=by nlinarith [(sq_le_sq₀ (abs_nonneg φr) (by norm_num)).mpr psmall,sq_abs φr]
  have force:|qBFQuarticForce h φr|≤(9/4+h)*|φr|:=by
    unfold qBFQuarticForce
    have E: -(9/4)*φr+h*φr^3=φr*(-(9/4)+h*φr^2):=by ring
    rw [E,abs_mul]
    have C:|-(9/4)+h*φr^2|≤9/4+h:=by
      rw [abs_le]
      exact ⟨by nlinarith [mul_nonneg hp (sq_nonneg φr)],
        by nlinarith [mul_le_mul_of_nonneg_left φ2 hp]⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right C (abs_nonneg _)
  have w:|r^(3/8:ℝ)*(r*qBFQuarticForce h φr)|≤(9/4+h)*((2:ℝ)^(11/8:ℝ)*δ):=by
    have E:r^(3/8:ℝ)*r=r^(11/8:ℝ):=by
      calc
        _=r^(3/8:ℝ)*r^(1:ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add rp];norm_num
    rw [←mul_assoc,E,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
    calc _≤r^(11/8:ℝ)*((9/4+h)*|φr|):=mul_le_mul_of_nonneg_left force (Real.rpow_nonneg rp.le _)
      _=(9/4+h)*|r^(11/8:ℝ)*φr|:=by rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)];ring
      _≤_:=mul_le_mul_of_nonneg_left v (by positivity)
  exact ⟨v.trans (by nlinarith [mul_nonneg (mul_nonneg Bp d0) hp,mul_nonneg Bp d0]),
    pp.trans (by nlinarith [mul_nonneg (mul_nonneg Bp d0) hp,mul_nonneg Bp d0]),
    w.trans (by nlinarith [mul_nonneg Bp d0])⟩

#print axioms compact_polar_weighted_gradient_readout
#print axioms compact_polar_physical_uniform_weights
end AdS4CFT3.Scalar.Thermal.Homogeneous
