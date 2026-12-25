import AdS4CFT3.StripThermalMinimum
/-! The actual cutoff is the same Poincaré coordinate δ for every
surface. The finite graph area is its limit after the local UV subtraction. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology
def normalizedDensity (Z t p:ℝ):ℝ:=sqrt (1/black (Z*t)+p^2)/t^2
def normalizedCut (Z:ℝ)(p:ℝ→ℝ)(e:ℝ):ℝ:=
  (∫t in e..1,normalizedDensity Z t (p t))-1/e
def physicalCut (Z:ℝ)(p:ℝ→ℝ)(δ:ℝ):ℝ:=
  (∫z in δ..Z,density z (p (z/Z)))-1/δ

theorem normalized_cut_exact {Z e:ℝ}{p:ℝ→ℝ}(hp:admissible Z p)(he:e∈Ioo 0 1):
    normalizedCut Z p e=(∫t in e..1,counter Z t (p t))-1:=by
  have ci:IntervalIntegrable (fun t=>counter Z t (p t)) volume e 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact hp.2.mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have A:(∫t in e..1,normalizedDensity Z t (p t))=∫t in e..1,counter Z t (p t)+1/t^2:=by
    apply intervalIntegral.integral_congr
    intro t ht
    change normalizedDensity Z t (p t)=counter Z t (p t)+1/t^2
    unfold normalizedDensity counter;ring
  have invI:(∫t in e..1,1/t^2)=1/e-1:=by
    have de(t:ℝ)(ht:t∈Ioo e 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
      have hn:(t:ℝ)≠0:=(he.1.trans ht.1).ne'
      convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) hn using 1 <;>ring
    have c:ContinuousOn (fun x:ℝ=> -1/x) (Icc e 1):=
      continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le c de ic];ring
  unfold normalizedCut
  rw [A,intervalIntegral.integral_add ci ic,invI];ring

theorem normalized_cut_limit {Z:ℝ}{p:ℝ→ℝ}(hp:admissible Z p):
    Tendsto (normalizedCut Z p) (𝓝[>]0) (𝓝 ((∫t in Ioo (0:ℝ) 1,counter Z t (p t))-1)):=by
  let g:=fun t=>counter Z t (p t)
  have ci:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact hp.2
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
  exact (normalized_cut_exact hp ⟨ht,ht'⟩).symm

theorem physical_cut_scale {Z δ:ℝ}(hz:Z∈Ioo 0 1)(hd:δ∈Ioo 0 Z)(p:ℝ→ℝ):
    physicalCut Z p δ=normalizedCut Z p (δ/Z)/Z:=by
  have eq:(∫z in δ..Z,density z (p (z/Z)))=
      ∫z in δ..Z,(1/Z^2)*normalizedDensity Z (z/Z) (p (z/Z)):=by
    apply intervalIntegral.integral_congr
    intro z ht
    rw [uIcc_of_le hd.2.le] at ht
    have hp:0<z:=hd.1.trans_le ht.1
    change density z (p (z/Z))= (1/Z^2)*normalizedDensity Z (z/Z) (p (z/Z))
    rw [pulled_density ⟨hp,ht.2.trans_lt hz.2⟩]
    unfold normalizedDensity
    rw [show Z*(z/Z)=z by field_simp [hz.1.ne']]
    field_simp [hp.ne',hz.1.ne']
  rw [physicalCut,eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t=>normalizedDensity Z t (p t)) hz.1.ne',
    div_self hz.1.ne',smul_eq_mul]
  unfold normalizedCut
  field_simp [hz.1.ne',hd.1.ne']

theorem physical_cut_limit {Z:ℝ}(hz:Z∈Ioo 0 1){p:ℝ→ℝ}(hp:admissible Z p):
    Tendsto (physicalCut Z p) (𝓝[>]0)
      (𝓝 (((∫t in Ioo (0:ℝ) 1,counter Z t (p t))-1)/Z)):=by
  have l:=((normalized_cut_limit hp).comp (StripRT.normalized_cutoff_tendsto hz.1)).div_const Z
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hz.1).filter_mono nhdsWithin_le_nhds] with δ hδ hZ
  exact (physical_cut_scale hz ⟨hδ,hZ⟩ p).symm

theorem graph_area_limit {Z:ℝ}(hz:Z∈Ioo 0 1){p q:ℝ→ℝ}(hp:admissible Z p)(hq:admissible Z q):
    Tendsto (fun δ=>physicalCut Z p δ+physicalCut Z q δ) (𝓝[>]0) (𝓝 (graphArea Z p q)):=by
  have h:=(physical_cut_limit hz hp).add (physical_cut_limit hz hq)
  convert h using 1
  unfold graphArea;ring

#print axioms physical_cut_limit
#print axioms graph_area_limit
end AdS4CFT3.StripThermal
