import AdS4CFT3.DiskThermalTrialIntegral
/-! Actual cutoff on the deformed surface: the boundary perimeter
subtraction uses physical z=R e^{m v(t)}t. The difference between
this term and 1/t vanishes; the area expansion is therefore a physical
renormalized trial-area expansion, not a formal integrand expansion. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology
def trialPhysicalCut (m e:ℝ):ℝ:=
  (∫t in e..1,shapeDensity m t (m*trial t) (m*trialD t))-exp (-m*trial e)/e

theorem trial_density_integrable {m:ℝ}(hm:|m|≤smallMass):
    IntegrableOn (trialFiniteDensity m) (Ioo (0:ℝ) 1):=by
  by_cases mn:m=0
  · subst m
    have h:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Ioo (0:ℝ) 1):=integrable_zero _ _ _
    apply h.congr_fun _ measurableSet_Ioo
    intro t ht;unfold trialFiniteDensity;rw [radial_zero];simp
  · obtain ⟨M,B⟩:=trial_second_bound
    have ti:IntegrableOn (trialSecond m) (Ioo (0:ℝ) 1):=by
      refine Measure.integrableOn_of_bounded (M:=M) (by simp)
        (show Measurable (trialSecond m) by unfold trialSecond radial shapeRadicand shapeBlack trial trialD firstRad;fun_prop).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact B m hm mn t ht
    have vi:IntegrableOn variation (Ioo (0:ℝ) 1):=
      ((show Continuous variation by unfold variation;fun_prop).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have H:IntegrableOn (fun t=>m*variation t+m^2*trialSecond m t) (Ioo (0:ℝ) 1):=(vi.const_mul m).add (ti.const_mul (m^2))
    apply H.congr_fun _ measurableSet_Ioo
    intro t ht
    change m*variation t+m^2*trialSecond m t=trialFiniteDensity m t
    unfold trialSecond variation firstRad trialFiniteDensity
    field_simp [mn,ht.1.ne'];ring

theorem physical_cut_exact {m e:ℝ}(hm:|m|≤smallMass)(he:e∈Ioo 0 1):
    trialPhysicalCut m e=(∫t in e..1,trialFiniteDensity m t)-1-(exp (-m*trial e)-1)/e:=by
  have ci:IntervalIntegrable (trialFiniteDensity m) volume e 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact (trial_density_integrable hm).mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have eq:(∫t in e..1,shapeDensity m t (m*trial t) (m*trialD t))=
      ∫t in e..1,trialFiniteDensity m t+1/t^2:=by
    rw [intervalIntegral.integral_of_le he.2.le,intervalIntegral.integral_of_le he.2.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ti:t∈Ioo (0:ℝ) 1:=⟨he.1.trans ht.1,ht.2⟩
    have h:=trial_black_bound (Ioo_subset_Icc_self ti) hm
    change shapeDensity m t (m*trial t) (m*trialD t)=trialFiniteDensity m t+1/t^2
    rw [shape_area ti (by linarith)]
    unfold trialFiniteDensity radial
    ring
  have invI:(∫t in e..1,1/t^2)=1/e-1:=by
    have de(t:ℝ)(ht:t∈Ioo e 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
      have hn:(t:ℝ)≠0:=(he.1.trans ht.1).ne'
      convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) hn using 1 <;>ring
    have c:ContinuousOn (fun x:ℝ=> -1/x) (Icc e 1):=
      continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le c de ic];ring
  unfold trialPhysicalCut
  rw [eq,intervalIntegral.integral_add ci ic,invI]
  ring

theorem trial_physical_limit {m:ℝ}(hm:|m|≤smallMass):
    Tendsto (trialPhysicalCut m) (𝓝[>]0) (𝓝 (trialFiniteArea m-1)):=by
  have ci:IntegrableOn (trialFiniteDensity m) (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact trial_density_integrable hm
  have h:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,trialFiniteDensity m t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using h 0 h0
  have L:Tendsto (fun e=>∫t in e..1,trialFiniteDensity m t) (𝓝[>]0) (𝓝 (∫t in (0:ℝ)..1,trialFiniteDensity m t)):=by
    apply T.tendsto.mono_left
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht.le,ht'.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at L
  have l:=(L.sub_const 1).sub (physical_counterterm_same m)
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (physical_cut_exact hm ⟨ht,ht'⟩).symm

def trialEntropy (L G R m:ℝ):ℝ:=2*Real.pi*L^2/(4*G)*trialFiniteArea (m*R^3)
def modularChange (L G R m:ℝ):ℝ:=m*modular R (energySlope L G)
def trialRelative (L G R m:ℝ):ℝ:=modularChange L G R m-trialEntropy L G R m

theorem relative_second {L G R:ℝ}(hR:0<R):
    Tendsto (fun m=>trialRelative L G R m/m^2) (𝓝[≠]0) (𝓝 (Real.pi*L^2*R^6/(560*G))):=by
  have hT:Tendsto (fun m:ℝ=>m*R^3) (𝓝[≠]0) (𝓝[≠]0):=by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h:ContinuousAt (fun m:ℝ=>m*R^3) 0:=by fun_prop
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact mul_ne_zero hm (pow_ne_zero 3 hR.ne')
  have H:=(trial_area_second.comp hT).const_mul (-2*Real.pi*L^2/(4*G)*R^6)
  have eq:(-2*Real.pi*L^2/(4*G)*R^6)*(-1/280)=Real.pi*L^2*R^6/(560*G):=by ring
  rw [eq] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have nz:m≠0:=hm
  unfold trialRelative modularChange trialEntropy
  rw [modular_exact hR]
  unfold energySlope
  change -2*Real.pi*L^2/(4*G)*R^6*((trialFiniteArea (m*R^3)-m*R^3/8)/(m*R^3)^2)=_
  field_simp [nz,hR.ne',Real.pi_ne_zero] <;>ring

#print axioms trial_physical_limit
#print axioms relative_second
end AdS4CFT3.DiskThermal
