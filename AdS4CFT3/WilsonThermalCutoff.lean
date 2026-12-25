import AdS4CFT3.WilsonThermalEnergetic
/-! Physical worldsheet cutoff and comparison with the straight pair.
Both candidates use exactly the same quark mass subtraction. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology
def normalizedDensity (Z t p:ℝ):ℝ:=sqrt (1+black (Z*t)*p^2)/t^2
def cut (Z:ℝ)(e:ℝ):ℝ:=(∫t in e..1,normalizedDensity Z t (turnSlope Z t))-1/e
def physicalCut (Z δ:ℝ):ℝ:=(∫z in δ..Z,density z (turnSlope Z (z/Z)))-1/δ
def straightCut (δ:ℝ):ℝ:=(∫z in δ..1,density z 0)-1/δ

theorem inverse_integral {e:ℝ}(he:e∈Ioo 0 1):
    (∫t in e..1,1/t^2)=1/e-1:=by
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have de(t:ℝ)(ht:t∈Ioo e 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
    have hn:(t:ℝ)≠0:=(he.1.trans ht.1).ne'
    convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) hn using 1 <;>ring
  have c:ContinuousOn (fun x:ℝ=> -1/x) (Icc e 1):=
    continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le c de ic];ring

theorem cut_exact {Z e:ℝ}(hz:Z∈Ioo 0 1)(he:e∈Ioo 0 1):
    cut Z e=(∫t in e..1,counter Z t (turnSlope Z t))-1:=by
  have ci:IntervalIntegrable (fun t=>counter Z t (turnSlope Z t)) volume e 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact (counter_integrable hz).mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have eq:(∫t in e..1,normalizedDensity Z t (turnSlope Z t))=
      ∫t in e..1,counter Z t (turnSlope Z t)+1/t^2:=by
    apply intervalIntegral.integral_congr
    intro t ht
    change normalizedDensity Z t (turnSlope Z t)=counter Z t (turnSlope Z t)+1/t^2
    unfold normalizedDensity counter;ring
  unfold cut
  rw [eq,intervalIntegral.integral_add ci ic,inverse_integral he];ring

theorem cut_limit {Z:ℝ}(hz:Z∈Ioo 0 1):
    Tendsto (cut Z) (𝓝[>]0) (𝓝 ((∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t))-1)):=by
  let g:=fun t=>counter Z t (turnSlope Z t)
  have ci:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact counter_integrable hz
  have h:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,g t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using h 0 h0
  have L:Tendsto (fun e=>∫t in e..1,g t) (𝓝[>]0) (𝓝 (∫t in (0:ℝ)..1,g t)):=by
    apply T.tendsto.mono_left
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht.le,ht'.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at L
  have l:=L.sub_const 1
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (cut_exact hz ⟨ht,ht'⟩).symm

theorem physical_scale {Z δ:ℝ}(hz:Z∈Ioo 0 1)(hd:δ∈Ioo 0 Z):
    physicalCut Z δ=cut Z (δ/Z)/Z:=by
  have eq:(∫z in δ..Z,density z (turnSlope Z (z/Z)))=
      ∫z in δ..Z,(1/Z^2)*normalizedDensity Z (z/Z) (turnSlope Z (z/Z)):=by
    apply intervalIntegral.integral_congr
    intro z ht
    rw [uIcc_of_le hd.2.le] at ht
    have hp:0<z:=hd.1.trans_le ht.1
    change density z (turnSlope Z (z/Z))= (1/Z^2)*normalizedDensity Z (z/Z) (turnSlope Z (z/Z))
    rw [induced_density ⟨hp,ht.2.trans_lt hz.2⟩]
    unfold normalizedDensity
    rw [show Z*(z/Z)=z by field_simp [hz.1.ne']]
    field_simp [hp.ne',hz.1.ne']
  rw [physicalCut,eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t=>normalizedDensity Z t (turnSlope Z t)) hz.1.ne',
    div_self hz.1.ne',smul_eq_mul]
  unfold cut
  field_simp [hz.1.ne',hd.1.ne']

theorem connected_cut_limit {Z:ℝ}(hz:Z∈Ioo 0 1):
    Tendsto (fun δ:ℝ=>2*physicalCut Z δ) (𝓝[>]0) (𝓝 (potential Z)):=by
  have l:=((cut_limit hz).comp (StripRT.normalized_cutoff_tendsto hz.1)).div_const Z
  have L:=l.const_mul (2:ℝ)
  have e:2*((∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t))-1)/Z=potential Z:=by unfold potential;ring
  have E:2*(((∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t))-1)/Z)=potential Z:=by linear_combination e
  rw [E] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hz.1).filter_mono nhdsWithin_le_nhds] with δ hδ hZ
  rw [physical_scale hz ⟨hδ,hZ⟩];rfl

theorem straight_cut_exact {δ:ℝ}(hd:δ∈Ioo 0 1):straightCut δ= -1:=by
  have eq:(∫z in δ..1,density z 0)=∫z in δ..1,1/z^2:=by
    rw [intervalIntegral.integral_of_le hd.2.le,intervalIntegral.integral_of_le hd.2.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro z hz
    change density z 0=1/z^2
    rw [induced_density ⟨hd.1.trans hz.1,hz.2⟩];simp
  unfold straightCut;rw [eq,inverse_integral hd];ring

theorem regulated_screening_difference {Z:ℝ}(hz:Z∈Ioo 0 1):
    Tendsto (fun δ=>2*physicalCut Z δ-2*straightCut δ) (𝓝[>]0) (𝓝 (screenedPotential Z)):=by
  have L:Tendsto (fun δ=>2*straightCut δ) (𝓝[>]0) (𝓝 (-2)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [near_zero] with δ hd
    rw [straight_cut_exact hd];ring
  have C:=(connected_cut_limit hz).sub L
  simpa [screenedPotential,sub_neg_eq_add] using C

#print axioms connected_cut_limit
#print axioms regulated_screening_difference
end AdS4CFT3.WilsonThermal
