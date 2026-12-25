import AdS4CFT3.WilsonThermalScreenBound
/-! The connected physical Wilson-loop separation is continuous on the
closed turning-depth interval, vanishes at both ends, and has a
strictly positive finite maximum. Every submaximal positive width
admits two different turning depths (no claim there are exactly two). -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

def width (Z:ℝ):ℝ:=2*Z*(∫t in Ioo (0:ℝ) 1,turnSlope Z t)

theorem q_closed_bounds {Z t:ℝ}(hZ:Z∈Icc 0 1)(ht:t∈Ioo 0 1):
    0≤q Z t ∧ q Z t≤t^2:=by
  have hzt:0≤Z*t:=mul_nonneg hZ.1 ht.1.le
  have hz1:Z*t<1:=by
    calc Z*t≤1*t:=mul_le_mul_of_nonneg_right hZ.2 ht.1.le
      _<1:=by simpa using ht.2
  have bt:0<black (Z*t):=by
    change 0<1-(Z*t)^3
    exact sub_pos.mpr (pow_lt_one₀ hzt hz1 (by norm_num))
  have b0:0≤black Z:=by
    change 0≤1-Z^3
    exact sub_nonneg.mpr (pow_le_one₀ hZ.1 hZ.2)
  have cmp:black Z≤black (Z*t):=by
    change 1-Z^3≤1-(Z*t)^3
    exact sub_le_sub_left (pow_le_pow_left₀ hzt (by nlinarith [mul_nonneg hZ.1 (sub_nonneg.mpr ht.2.le)]) 3) 1
  unfold q
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (sqrt_pos.mpr bt)).mpr
  simpa only [mul_comm (sqrt (black (Z*t))) (t^2)] using mul_le_mul_of_nonneg_right (sqrt_le_sqrt cmp) (sq_nonneg t)

theorem slope_continuous_closed {t:ℝ}(ht:t∈Ioo 0 1):
    ContinuousOn (fun Z=>turnSlope Z t) (Icc 0 1):=by
  have bt (Z:ℝ)(hZ:Z∈Icc (0:ℝ) 1):0<black (Z*t):=by
    change 0<1-(Z*t)^3
    have h:Z*t≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hZ.2)]
    exact sub_pos.mpr (pow_lt_one₀ (mul_nonneg hZ.1 ht.1.le) (h.trans_lt ht.2) (by norm_num))
  have Q:ContinuousOn (fun Z=>q Z t) (Icc 0 1):=by
    unfold q
    have C:Continuous (fun Z:ℝ=>sqrt (black Z)*t^2):=by unfold black StripThermal.black;fun_prop
    have D:Continuous (fun Z:ℝ=>sqrt (black (Z*t))):=by unfold black StripThermal.black;fun_prop
    exact C.continuousOn.div D.continuousOn (fun Z hZ=>(sqrt_pos.mpr (bt Z hZ)).ne')
  unfold turnSlope
  have C:ContinuousOn (fun Z=>sqrt (1-(q Z t)^2)) (Icc (0:ℝ) 1):=
    continuous_sqrt.comp_continuousOn (continuousOn_const.sub (Q.pow 2))
  have D:ContinuousOn (fun Z:ℝ=>sqrt (black (Z*t))) (Icc 0 1):=by unfold black StripThermal.black;fun_prop
  apply Q.div (C.mul D)
  intro Z hZ
  have qb:=q_closed_bounds hZ ht
  have qp:q Z t<1:=qb.2.trans_lt (pow_lt_one₀ ht.1.le ht.2 (by norm_num : 2≠0))
  exact mul_ne_zero (sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ qb.1 qp (by norm_num)))).ne'
    (sqrt_pos.mpr (bt Z hZ)).ne'

theorem slope_zero (t:ℝ):turnSlope 0 t=StripRT.turnSlope t:=by
  unfold turnSlope q black StripThermal.black StripRT.turnSlope
  simp only [zero_pow (by decide:3≠0),mul_zero,sub_zero,sqrt_one,one_mul,div_one,zero_mul]
  rw [←pow_mul];norm_num

theorem slope_one (t:ℝ):turnSlope 1 t=0:=by
  unfold turnSlope q black StripThermal.black;simp

theorem slope_closed_bound {Z t:ℝ}(hZ:Z∈Icc 0 1)(ht:t∈Ioo 0 1):
    ‖turnSlope Z t‖≤horizonWeight t:=by
  have dw:0<horizonWeight t:=rpow_pos_of_pos (sub_pos.mpr ht.2) _
  rcases eq_or_lt_of_le hZ.1 with e|p
  · rw [←e,slope_zero,Real.norm_eq_abs,abs_of_nonneg (StripRT.turnSlope_nonneg t)]
    have d:0<1-t:=sub_pos.mpr ht.2
    have f:0<1-t^4:=StripRT.turnPositive ht
    have l:1-t≤1-t^4:=by
      have h:t^4≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le : t^3≤1))]
      linarith
    calc
      StripRT.turnSlope t≤1/sqrt (1-t):=by
        unfold StripRT.turnSlope
        exact div_le_div₀ zero_le_one (pow_le_one₀ ht.1.le ht.2.le) (sqrt_pos.mpr d) (sqrt_le_sqrt l)
      _≤horizonWeight t:=by
        unfold horizonWeight
        rw [sqrt_eq_rpow,one_div,←rpow_neg d.le]
        exact rpow_le_rpow_of_exponent_ge d (by linarith [ht.1]) (by norm_num)
  · rcases eq_or_lt_of_le hZ.2 with e|l
    · rw [e,slope_one,norm_zero];exact dw.le
    · have H:Z∈Ioo 0 1:=⟨p,l⟩
      have hh:=slope_vacuum_majorant H ht
      have F:horizonFactor Z≤1:=by
        have b:black Z≤1:=by change 1-Z^3≤1;exact sub_le_self _ (pow_nonneg p.le 3)
        unfold horizonFactor
        have a:sqrt (black Z)≤1:=by simpa using sqrt_le_sqrt b
        simpa using sqrt_le_sqrt a
      rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
      exact (horizon_majorant H ht).trans (by nlinarith [mul_le_mul_of_nonneg_right F dw.le])

theorem width_continuous:ContinuousOn width (Icc 0 1):=by
  unfold width
  apply (continuousOn_const.mul continuous_id.continuousOn).mul
  apply continuousOn_of_dominated (bound:=horizonWeight)
  · intro Z hZ
    apply Measurable.aestronglyMeasurable;unfold turnSlope q black StripThermal.black;fun_prop
  · intro Z hZ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact slope_closed_bound hZ ht
  · exact horizon_weight_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact slope_continuous_closed ht

theorem width_endpoints:width 0=0 ∧ width 1=0:=by
  unfold width
  constructor
  · simp
  · have h:(∫t in Ioo (0:ℝ) 1,turnSlope 1 t)=0:=by simp [slope_one]
    rw [h];ring

theorem width_positive {Z:ℝ}(hz:Z∈Ioo 0 1):0<width Z:=by
  have i:=thermal_slope_integrable hz
  have np:0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] turnSlope Z:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (slope_vacuum_majorant hz ht).1
  have s:(Ioo (0:ℝ) 1)⊆Function.support (turnSlope Z):=by
    intro t ht
    have hzt:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
    have qp:=q_bounds hz ht
    unfold Function.support turnSlope
    exact (div_pos qp.1 (mul_pos (sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ qp.1.le qp.2 (by norm_num)))) (sqrt_pos.mpr (StripThermal.black_pos hzt)))).ne'
  have I:0<∫t in Ioo (0:ℝ) 1,turnSlope Z t:=by
    apply (integral_pos_iff_support_of_nonneg_ae np i).mpr
    have h:(volume.restrict (Ioo (0:ℝ) 1)) (Ioo (0:ℝ) 1)>0:=by simp [Measure.restrict_apply measurableSet_Ioo]
    exact h.trans_le (measure_mono s)
  unfold width
  exact mul_pos (mul_pos (by norm_num) hz.1) I

theorem maximal_connected_separation :
    ∃ Z:ℝ,Z∈Ioo 0 1 ∧ 0<width Z ∧ ∀ z∈Icc (0:ℝ) 1,width z≤width Z:=by
  obtain ⟨Z,hZ,M⟩:=isCompact_Icc.exists_isMaxOn (⟨(1/2:ℝ),by norm_num⟩ : (Icc (0:ℝ) 1).Nonempty) width_continuous
  have half:0<width (1/2):=width_positive (by norm_num)
  have p:0<width Z:=half.trans_le (M (by norm_num : (1/2:ℝ)∈Icc 0 1))
  have Z0:Z≠0:=by intro eq;rw [eq,width_endpoints.1] at p;exact (lt_irrefl _ p)
  have Z1:Z≠1:=by intro eq;rw [eq,width_endpoints.2] at p;exact (lt_irrefl _ p)
  exact ⟨Z,⟨lt_of_le_of_ne hZ.1 Z0.symm,lt_of_le_of_ne hZ.2 Z1⟩,p,M⟩

theorem two_connected_depths {Z w:ℝ}(hz:Z∈Ioo 0 1)(hw:0<w)(hW:w<width Z):
    ∃ a b:ℝ,0<a ∧ a<Z ∧ Z<b ∧ b<1 ∧ width a=w ∧ width b=w:=by
  have c1:ContinuousOn width (Icc 0 Z):=width_continuous.mono (Icc_subset_Icc le_rfl hz.2.le)
  have c2:ContinuousOn width (Icc Z 1):=width_continuous.mono (Icc_subset_Icc hz.1.le le_rfl)
  have hw1:w∈Icc (width 0) (width Z):=⟨by rw [width_endpoints.1];exact hw.le,hW.le⟩
  have hw2:w∈Icc (width 1) (width Z):=⟨by rw [width_endpoints.2];exact hw.le,hW.le⟩
  obtain ⟨a,ha,ea⟩:=intermediate_value_Icc hz.1.le c1 hw1
  obtain ⟨b,hb,eb⟩:=intermediate_value_Icc' hz.2.le c2 hw2
  have a0:a≠0:=by intro e;rw [e,width_endpoints.1] at ea;linarith
  have az:a≠Z:=by intro e;rw [e] at ea;linarith
  have bz:b≠Z:=by intro e;rw [e] at eb;linarith
  have b1:b≠1:=by intro e;rw [e,width_endpoints.2] at eb;linarith
  exact ⟨a,b,lt_of_le_of_ne ha.1 a0.symm,lt_of_le_of_ne ha.2 az,lt_of_le_of_ne hb.1 bz.symm,lt_of_le_of_ne hb.2 b1,ea,eb⟩

#print axioms width_continuous
#print axioms maximal_connected_separation
#print axioms two_connected_depths
end AdS4CFT3.WilsonThermal
