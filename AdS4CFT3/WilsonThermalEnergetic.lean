import AdS4CFT3.WilsonThermalLimits
/-! Near the horizon, the deep connected Wilson worldsheet has higher
renormalized action than two straight worldsheets, while the shallow
branch has negative Coulomb potential. This is an energetic screening
comparison in addition to the finite maximum separation. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem counter_integrable {Z:ℝ}(hZ:Z∈Ioo 0 1):
    IntegrableOn (fun t=>counter Z t (turnSlope Z t)) (Ioo (0:ℝ) 1):=by
  have ci:=calibration_integrable (Ioo_subset_Icc_self hZ)
  have si:=thermal_slope_integrable hZ
  have H:IntegrableOn (fun t=>calibration Z t+sqrt (black Z)*turnSlope Z t) (Ioo (0:ℝ) 1):=ci.add (si.const_mul _)
  apply H.congr_fun _ measurableSet_Ioo
  intro t ht;exact slope_saturates hZ ht

theorem counter_nonneg {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    0≤counter Z t (turnSlope Z t):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have b:0<black (Z*t):=StripThermal.black_pos hz
  unfold counter
  apply div_nonneg _ (sq_nonneg _)
  have h:1≤1+black (Z*t)*turnSlope Z t^2:=by linarith [mul_nonneg b.le (sq_nonneg (turnSlope Z t))]
  exact sub_nonneg.mpr (by simpa using sqrt_le_sqrt h)

theorem slope_sqrt_exact {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    sqrt (1+black (Z*t)*turnSlope Z t^2)=1/sqrt (1-q Z t^2):=by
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
  unfold turnSlope
  change sqrt (1+black (Z*t)*(q Z t/(A*B))^2)=1/A
  rw [←Bs]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr ap).le).mp
  rw [sq_sqrt (by positivity),div_pow,mul_pow,div_pow,one_pow]
  field_simp [ap.ne',bp.ne']
  nlinarith

theorem counter_lower {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    black Z*t^2/(2*black (Z*t))≤counter Z t (turnSlope Z t):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have B:=StripThermal.black_pos hz
  have z:=StripThermal.black_pos hZ
  have qp:=q_bounds hZ ht
  have pos:0<1-q Z t^2:=sub_pos.mpr (pow_lt_one₀ qp.1.le qp.2 (by norm_num))
  set A:=sqrt (1-q Z t^2)
  have ap:0<A:=sqrt_pos.mpr pos
  have As:A^2=1-q Z t^2:=sq_sqrt pos.le
  have a1:A≤1:=by nlinarith
  have sq:q Z t^2=black Z*t^4/black (Z*t):=by
    unfold q
    rw [div_pow,mul_pow,sq_sqrt z.le,sq_sqrt B.le]
    ring
  have E:1/A-1=q Z t^2/(A*(1+A)):=by
    field_simp [ap.ne',show 1+A≠0 by positivity];nlinarith
  have h: A*(1+A)≤2:=by nlinarith
  have L:q Z t^2/2≤1/A-1:=by
    rw [E]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ap (by positivity)) h
  rw [sq] at L
  unfold counter
  rw [slope_sqrt_exact hZ ht]
  change black Z*t^2/(2*black (Z*t))≤(1/A-1)/t^2
  apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr
  convert L using 1
  ring

theorem near_horizon_lower {Z t:ℝ}(hZ:Z∈Ioo (1/2) 1)(ht:t∈Icc (1/2) Z):
    black Z/(48*(1-t))≤counter Z t (turnSlope Z t):=by
  have hz:Z∈Ioo (0:ℝ) 1:=⟨by linarith [hZ.1],hZ.2⟩
  have ti:t∈Ioo (0:ℝ) 1:=⟨by linarith [ht.1],ht.2.trans_lt hZ.2⟩
  have zt:Z*t∈Ioo (0:ℝ) 1:=⟨mul_pos hz.1 ti.1,(mul_lt_mul_of_pos_left ti.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have hb:=StripThermal.black_pos zt
  have fz:=StripThermal.black_pos hz
  have d:0<1-t:=sub_pos.mpr ti.2
  have bb:black (Z*t)≤6*(1-t):=by
    have ztb:(Z*t)^2≤1:=pow_le_one₀ zt.1.le zt.2.le
    have s:1-Z*t≤2*(1-t):=by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ti.1.le,sq_nonneg (1-t)]
    calc black (Z*t)=(1-Z*t)*(1+Z*t+(Z*t)^2):=by unfold black StripThermal.black;ring
      _≤(1-Z*t)*3:=mul_le_mul_of_nonneg_left (by linarith [zt.2.le]) (sub_nonneg.mpr zt.2.le)
      _≤6*(1-t):=by linarith
  have tp:1/4≤t^2:=by nlinarith [ht.1,sq_nonneg (t-1/2)]
  apply le_trans _ (counter_lower hz ti)
  apply (div_le_div_iff₀ (by positivity : 0<48*(1-t)) (by positivity : 0<2*black (Z*t))).mpr
  have h:2*black (Z*t)≤t^2*(48*(1-t)):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) d.le]
  nlinarith [mul_le_mul_of_nonneg_left h fz.le]

theorem counter_log_lower {Z:ℝ}(hZ:Z∈Ioo (1/2) 1):
    black Z*(log (1/2)-log (1-Z))/48≤∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t):=by
  have hz:Z∈Ioo (0:ℝ) 1:=⟨by linarith [hZ.1],hZ.2⟩
  have ci:=counter_integrable hz
  have ic:IntervalIntegrable (fun t:ℝ=>counter Z t (turnSlope Z t)) volume (1/2) Z:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hZ.1.le]
    exact ci.mono_set (Ioo_subset_Ioo (by norm_num) hz.2.le)
  have B:ContinuousOn (fun t:ℝ=>black Z/(48*(1-t))) (uIcc (1/2) Z):=by
    refine (continuousOn_const (c:=black Z)).div (show ContinuousOn (fun t:ℝ=>48*(1-t)) _ by fun_prop) ?_
    rw [uIcc_of_le hZ.1.le];intro t ht;exact mul_ne_zero (by norm_num) (sub_pos.mpr (ht.2.trans_lt hz.2)).ne'
  have L:=intervalIntegral.integral_mono_on hZ.1.le B.intervalIntegrable ic (fun t ht=>near_horizon_lower hZ ht)
  have eq:(∫t in (1/2:ℝ)..Z,black Z/(48*(1-t)))=black Z*(log (1/2)-log (1-Z))/48:=by
    have e:(∫t in (1/2:ℝ)..Z,black Z/(48*(1-t)))=
      ∫t in (1/2:ℝ)..Z,(black Z*5/12)*(1/(20*(1-t))):=by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hZ.1.le] at ht
      have hn:1-t≠0:=(sub_pos.mpr (ht.2.trans_lt hZ.2)).ne'
      change black Z/(48*(1-t))=(black Z*5/12)*(1/(20*(1-t)))
      field_simp [hn] <;>ring
    rw [e,intervalIntegral.integral_const_mul,StripThermal.log_integral hZ]
    ring
  rw [eq,intervalIntegral.integral_of_le hZ.1.le,integral_Ioc_eq_integral_Ioo] at L
  have M:=setIntegral_mono_set ci (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact counter_nonneg hz ht)
    ((Ioo_subset_Ioo (by norm_num : (0:ℝ)≤1/2) hz.2.le).eventuallySubset)
  exact L.trans M

theorem deep_potential_positive:∀ᶠ Z:ℝ in 𝓝[<]1,0<screenedPotential Z:=by
  have h:Tendsto (fun Z:ℝ=>log (1-Z)) (𝓝[<]1) atBot:=Real.tendsto_log_nhdsGT_zero.comp StripThermal.one_minus_left
  have ev:=h.eventually (eventually_lt_atBot (log (1/2)-48))
  filter_upwards [ev,near_one,(eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z lg hz lo
  have e:=counter_log_lower ⟨lo,hz.2⟩
  have b:=StripThermal.black_pos hz
  have l:black Z>1-Z:=by
    change 1-Z^3>1-Z
    nlinarith [mul_pos hz.1 (sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2≠0)))]
  have J:1-Z<∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t):=by
    nlinarith [mul_pos b (show 0<log (1/2)-log (1-Z)-48 by linarith)]
  unfold screenedPotential potential
  apply (mul_lt_mul_iff_right₀ hz.1).mp
  field_simp [hz.1.ne'];linarith

#print axioms counter_lower
#print axioms deep_potential_positive
end AdS4CFT3.WilsonThermal
