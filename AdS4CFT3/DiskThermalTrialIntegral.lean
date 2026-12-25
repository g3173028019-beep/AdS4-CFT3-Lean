import AdS4CFT3.DiskThermalTrialMajorant
/-! The true deformed surface area has the minimized Taylor coefficient
-1/280. The proof exchanges the second quotient with the radial integral
by an explicit bound uniform to t=0 and t=1. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology

def trialFiniteDensity (m t:ℝ):ℝ:=(sqrt (radial t (trial t) (trialD t) m)-1)/t^2
def trialFiniteArea (m:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,trialFiniteDensity m t

theorem trial_integral_second :
    Tendsto (fun m=>(∫t in Ioo (0:ℝ) 1,trialSecond m t)) (𝓝[≠]0) (𝓝 (-1/280)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  obtain ⟨M,B⟩:=trial_second_bound
  have E:∀ᶠ m:ℝ in 𝓝[≠]0,|m|≤smallMass ∧ m≠0:=by
    have e:∀ᶠ m:ℝ in 𝓝 0, |m|≤smallMass:=by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr smallMass_pos) smallMass_pos] with m hm
      exact (abs_lt.mpr hm).le
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with m h1 h2
    exact ⟨h1,h2⟩
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=trialSecond) (f:=fun t=>quadratic t (trial t) (trialD t)) (fun _=>M)
    (Eventually.of_forall fun m=>(show Measurable (trialSecond m) by unfold trialSecond radial shapeRadicand shapeBlack trial trialD firstRad;fun_prop).aestronglyMeasurable)
    (E.mono fun m hm=>by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact B m hm.1 hm.2 t ht)
    (by dsimp [μ];simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact trial_second_point ht)
  change Tendsto _ (𝓝[≠]0) (𝓝 (quadraticArea trial trialD)) at H
  rwa [trial_area] at H

theorem trial_integral_exact {m:ℝ}(hm:|m|≤smallMass)(mn:m≠0):
    trialFiniteArea m=m/8+m^2*(∫t in Ioo (0:ℝ) 1,trialSecond m t):=by
  obtain ⟨M,B⟩:=trial_second_bound
  have ti:IntegrableOn (trialSecond m) (Ioo (0:ℝ) 1):=by
    refine Measure.integrableOn_of_bounded (M:=M) (by simp)
      (show Measurable (trialSecond m) by unfold trialSecond radial shapeRadicand shapeBlack trial trialD firstRad;fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact B m hm mn t ht
  have vi:IntegrableOn variation (Ioo (0:ℝ) 1):=
    ((show Continuous variation by unfold variation;fun_prop).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have eq:trialFiniteArea m=(∫t in Ioo (0:ℝ) 1,m*variation t+m^2*trialSecond m t):=by
    unfold trialFiniteArea
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    unfold trialFiniteDensity variation trialSecond firstRad
    field_simp [mn,ht.1.ne'];ring
  rw [eq,integral_add (vi.const_mul m) (ti.const_mul (m^2)),integral_const_mul,integral_const_mul,variation_integral]
  ring

theorem trial_area_second :
    Tendsto (fun m=>(trialFiniteArea m-m/8)/m^2) (𝓝[≠]0) (𝓝 (-1/280)):=by
  apply trial_integral_second.congr'
  have e:∀ᶠ m:ℝ in 𝓝 0, |m|≤smallMass:=by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr smallMass_pos) smallMass_pos] with m hm
    exact (abs_lt.mpr hm).le
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with m hm mn
  have nz:m≠0:=mn
  rw [trial_integral_exact hm nz]
  field_simp [nz] <;>ring

/-- Physical cutoff counterterm R/z, using z=R exp(m trial(t)) t,
differs from 1/t by a term vanishing at the boundary. -/
theorem physical_counterterm_same (m:ℝ):
    Tendsto (fun t:ℝ=>(exp (-m*trial t)-1)/t) (𝓝[>]0) (𝓝 0):=by
  have T:=trial_derivative 0
  have h:HasDerivAt (fun t:ℝ=> exp (-m*trial t)) 0 0:=by simpa [trial,trialD] using (T.const_mul (-m)).exp
  have H:=hasDerivAt_iff_tendsto_slope.mp h
  rw [show _root_.slope (fun t:ℝ=> exp (-m*trial t)) 0=(fun t=>(exp (-m*trial t)-1)/t) by
    funext t;rw [_root_.slope_def_field];simp [trial]] at H
  exact H.mono_left (nhdsWithin_mono _ (fun _ hx=>ne_of_gt hx))

#print axioms trial_integral_exact
#print axioms trial_area_second
#print axioms physical_counterterm_same
end AdS4CFT3.DiskThermal
