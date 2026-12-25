import AdS4CFT3.WilsonThermalCalibration
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set MeasureTheory Filter
open scoped Topology

theorem q_le {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):q Z t≤t^2:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have B:=StripThermal.black_pos hz
  have cmp:black Z≤black (Z*t):=by
    change 1-Z^3≤1-(Z*t)^3
    exact sub_le_sub_left (pow_le_pow_left₀ hz.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
  unfold q
  apply (div_le_iff₀ (sqrt_pos.mpr B)).mpr
  simpa only [mul_comm (sqrt (black (Z*t))) (t^2)] using mul_le_mul_of_nonneg_right (sqrt_le_sqrt cmp) (sq_nonneg t)

theorem slope_saturates {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    calibration Z t+sqrt (black Z)*turnSlope Z t=counter Z t (turnSlope Z t):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have Bp:=sqrt_pos.mpr (StripThermal.black_pos hz)
  have qp:=q_bounds hZ ht
  have pos:0<1-q Z t^2:=sub_pos.mpr (pow_lt_one₀ qp.1.le qp.2 (by norm_num))
  set A:=sqrt (1-q Z t^2)
  set B:=sqrt (black (Z*t))
  have ap:0<A:=sqrt_pos.mpr pos
  have bp:0<B:=Bp
  have As:A^2=1-q Z t^2:=sq_sqrt pos.le
  have Bs:B^2=black (Z*t):=sq_sqrt (StripThermal.black_pos hz).le
  have E:sqrt (1+black (Z*t)*turnSlope Z t^2)=1/A:=by
    unfold turnSlope
    change sqrt (1+black (Z*t)*(q Z t/(A*B))^2)=1/A
    rw [←Bs]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr ap).le).mp
    rw [sq_sqrt (by positivity),div_pow,mul_pow,div_pow,one_pow]
    field_simp [ap.ne',bp.ne']
    nlinarith
  have H:sqrt (black Z)*t^2=q Z t*B:=by
    unfold q;change sqrt (black Z)*t^2=(sqrt (black Z)*t^2/B)*B
    field_simp [bp.ne']
  unfold calibration counter
  rw [E]
  unfold turnSlope
  change (A-1)/t^2+sqrt (black Z)*(q Z t/(A*B))=(1/A-1)/t^2
  field_simp [ap.ne',bp.ne',ht.1.ne']
  nlinarith [congrArg (fun x:ℝ=>x*q Z t) H,congrArg (fun x:ℝ=>x*B) As]

theorem slope_vacuum_majorant {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    0≤turnSlope Z t ∧ turnSlope Z t≤StripRT.turnSlope t/sqrt (black Z):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have qb:=q_bounds hZ ht
  have cmp:=q_le hZ ht
  have h:1-t^4≤1-q Z t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr cmp) (add_nonneg (sq_nonneg t) qb.1.le)]
  have blackcmp:black Z≤black (Z*t):=by
    change 1-Z^3≤1-(Z*t)^3
    exact sub_le_sub_left (pow_le_pow_left₀ hz.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
  have fz:=StripThermal.black_pos hZ
  have qq:=StripRT.turnPositive ht
  unfold turnSlope StripRT.turnSlope
  constructor
  · exact div_nonneg qb.1.le (by positivity)
  · rw [div_div]
    apply div_le_div₀ (sq_nonneg t) cmp (mul_pos (sqrt_pos.mpr qq) (sqrt_pos.mpr fz))
    exact mul_le_mul (sqrt_le_sqrt h) (sqrt_le_sqrt blackcmp) (sqrt_nonneg _) (sqrt_nonneg _)

theorem thermal_slope_integrable {Z:ℝ}(hZ:Z∈Ioo 0 1):
    IntegrableOn (turnSlope Z) (Ioo (0:ℝ) 1):=by
  apply Integrable.mono' (StripRT.slope_integrable.div_const (sqrt (black Z)))
  · apply Measurable.aestronglyMeasurable;unfold turnSlope q black StripThermal.black;fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h:=slope_vacuum_majorant hZ ht
    rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2

#print axioms slope_saturates
#print axioms thermal_slope_integrable
end AdS4CFT3.WilsonThermal
