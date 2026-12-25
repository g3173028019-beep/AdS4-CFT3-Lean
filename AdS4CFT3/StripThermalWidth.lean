import AdS4CFT3.StripThermalEntropyLimit
/-! Every positive strip width has a unique turning depth of this
regular thermal RT solution family. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

theorem slope_mono {a b t:ℝ}(ha:0≤a)(hab:a≤b)(hb:b<1)(ht:t∈Ioo 0 1):
    slope a t≤slope b t:=by
  have bt:0≤b*t:=mul_nonneg (ha.trans hab) ht.1.le
  have bt1:b*t<1:=by
    calc b*t≤b*1:=mul_le_mul_of_nonneg_left ht.2.le (ha.trans hab)
      _<1:=by simpa using hb
  have ab:a*t≤b*t:=mul_le_mul_of_nonneg_right hab ht.1.le
  have at0:0≤a*t:=mul_nonneg ha ht.1.le
  have hB:0<black (b*t):=by unfold black;exact sub_pos.mpr (pow_lt_one₀ bt bt1 (by norm_num))
  have h: black (b*t)≤black (a*t):=by unfold black;exact sub_le_sub_left (pow_le_pow_left₀ at0 ab 3) 1
  unfold slope
  exact div_le_div_of_nonneg_left (StripRT.turnSlope_nonneg t) (sqrt_pos.mpr hB) (sqrt_le_sqrt h)

theorem width_continuous_on {r:ℝ}(hr:r∈Ioo 0 1):
    ContinuousOn width (Icc 0 r):=by
  unfold width
  apply (continuousOn_const.mul continuous_id.continuousOn).mul
  apply continuousOn_of_dominated (bound:=slope r)
  · intro Z hZ
    apply Measurable.aestronglyMeasurable;unfold slope black StripRT.turnSlope;fun_prop
  · intro Z hZ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have non:0≤slope Z t:=div_nonneg (StripRT.turnSlope_nonneg t) (sqrt_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg non]
    exact slope_mono hZ.1 hZ.2 hr.2 ht
  · exact slope_integrable_thermal hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold slope black
    apply continuousOn_const.div (by fun_prop)
    intro Z hZ
    apply (sqrt_pos.mpr _).ne'
    have zt:0≤Z*t:=mul_nonneg hZ.1 ht.1.le
    have zt1:Z*t<1:=by
      calc Z*t≤Z*1:=mul_le_mul_of_nonneg_left ht.2.le hZ.1
       _<1:=by simpa using hZ.2.trans_lt hr.2
    exact sub_pos.mpr (pow_lt_one₀ zt zt1 (by norm_num))

theorem slope_vacuum_lower {Z:ℝ}(hz:Z∈Ioo 0 1):
    StripRT.widthConstant≤∫t in Ioo (0:ℝ) 1,slope Z t:=by
  change (∫t in Ioo (0:ℝ) 1,StripRT.turnSlope t)≤_
  apply integral_mono_ae StripRT.slope_integrable (slope_integrable_thermal hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h:=slope_mono (a:=0) (b:=Z) (by norm_num) hz.1.le hz.2 ht
  simpa [slope,black] using h

theorem width_strict {a b:ℝ}(ha:a∈Ioo 0 1)(hb:b∈Ioo 0 1)(hab:a<b):
    width a<width b:=by
  have M:=integral_mono_ae (slope_integrable_thermal ha) (slope_integrable_thermal hb)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact slope_mono ha.1.le hab.le hb.2 ht)
  have A:0<∫t in Ioo (0:ℝ) 1,slope a t:=StripRT.widthConstant_pos.trans_le (slope_vacuum_lower ha)
  have h:=mul_lt_mul_of_pos_right (show 2*a<2*b by linarith) A
  unfold width
  exact h.trans_le (mul_le_mul_of_nonneg_left M (mul_nonneg (by norm_num) hb.1.le))

theorem unique_turning_depth {w:ℝ}(hw:0<w):∃! Z:ℝ, Z∈Ioo 0 1 ∧ width Z=w:=by
  have H:=width_diverges.eventually (eventually_ge_atTop w)
  have ev : ∀ᶠ Z:ℝ in 𝓝[<]1, Z∈Ioo 0 1 ∧ w≤width Z:=by
    filter_upwards [H,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z hZ h1 h0
    exact ⟨⟨h0,h1⟩,hZ⟩
  obtain ⟨r,hr,wr⟩:=ev.exists
  have W0:width 0=0:=by simp [width]
  have hmem:w∈Icc (width 0) (width r):=⟨by rw [W0];exact hw.le,wr⟩
  obtain ⟨Z,hZ,eq⟩:=intermediate_value_Icc hr.1.le (width_continuous_on hr) hmem
  have Zp:0<Z:=by
    apply lt_of_le_of_ne hZ.1
    intro e;rw [←e,W0] at eq;linarith
  have zi:Z∈Ioo 0 1:=⟨Zp,hZ.2.trans_lt hr.2⟩
  refine ⟨Z,⟨zi,eq⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y Z with l|e|g
  · have h:=width_strict hy.1 zi l;rw [hy.2,eq] at h;exact (lt_irrefl _ h).elim
  · exact e
  · have h:=width_strict zi hy.1 g;rw [hy.2,eq] at h;exact (lt_irrefl _ h).elim

#print axioms width_continuous_on
#print axioms unique_turning_depth
end AdS4CFT3.StripThermal
