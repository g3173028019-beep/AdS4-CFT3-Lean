import AdS4CFT3.ThermalHairPolarDynamicNormalizedIncomingFamilyGlue

/-!
# Full metric and scalar analytic canonical incoming traces

In addition to the leading metric source and the two true BF
coefficients, a normalized incoming column has physical metric
shear h and subleading current j. Their asymptotic definitions
are unique for the actual exterior column. Consequently the
regular advanced normalization and common optical phase
identify these traces across local analytic apertures just as
they identify the source entries themselves. The full five
trace family is holomorphic on the growing half-plane.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem metric_trace_readouts_unique {P:PhysicalWeylProblem}
    {z m h j m' h' j':ℂ} {w v:ℝ→Cell}
    (W:MetricTrace z w m h j) (V:MetricTrace z v m' h' j')
    (E:∀r>P.R,w r=v r):m=m'∧h=h'∧j=j':=by
  have ev:∀ᶠ r in atTop,w r=v r:=(eventually_gt_atTop P.R).mono E
  have em:m=m':=tendsto_nhds_unique (W.angular.congr'
    (ev.mono (fun r e=>by rw [e]))) V.angular
  have eh:h=h':=tendsto_nhds_unique (W.lapse.congr'
    (ev.mono (fun r e=>by rw [e]))) V.lapse
  have ej:j=j':=tendsto_nhds_unique (W.current.congr'
    (ev.mono (fun r e=>by rw [e,em]))) V.current
  exact ⟨em,eh,ej⟩

structure FullNormalizedPair (P:PhysicalWeylProblem) (z:ℂ) extends NormalizedAdvancedPair P z where
  h : Fin 2→ℂ
  j : Fin 2→ℂ
  trace : ∀i,MetricTrace z (w i) (m i) (h i) (j i)

theorem full_normalized_pair_trace_unique {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z:ℂ} (zn:z≠0) (H K:FullNormalizedPair P z)
    (phase:H.phase=K.phase) (i:Fin 2):
    H.m i=K.m i∧H.α i=K.α i∧H.β i=K.β i∧H.h i=K.h i∧H.j i=K.j i:=by
  have src:=normalized_advanced_pair_source_unique_common_phase B zn
    H.toNormalizedAdvancedPair K.toNormalizedAdvancedPair phase i
  have fields:=normalized_advanced_pair_unique_common_phase B zn
    H.toNormalizedAdvancedPair K.toNormalizedAdvancedPair phase i
  have metric:=metric_trace_readouts_unique (P:=P) (H.trace i) (K.trace i) fields
  exact ⟨src.1,src.2.1,src.2.2,metric.2.1,metric.2.2⟩

structure LocalFullNormalizedIncomingFamily (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z₀:ℂ) where
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  h : Fin 2→ℂ→ℂ
  j : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticAt ℂ (m i) z₀
  αAnalytic : ∀i,AnalyticAt ℂ (α i) z₀
  βAnalytic : ∀i,AnalyticAt ℂ (β i) z₀
  hAnalytic : ∀i,AnalyticAt ℂ (h i) z₀
  jAnalytic : ∀i,AnalyticAt ℂ (j i) z₀
  physical : ∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→∃H:FullNormalizedPair P z,
    H.phase=(fun r=>Complex.exp (z*(τ r:ℂ)))∧
    (∀i,H.m i=m i z)∧(∀i,H.α i=α i z)∧(∀i,H.β i=β i z)∧
    (∀i,H.h i=h i z)∧(∀i,H.j i=j i z)

def LocalFullNormalizedIncomingFamily.toSource {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z₀:ℂ}
    (L:LocalFullNormalizedIncomingFamily P τ z₀):LocalNormalizedIncomingFamily P τ z₀:=by
  refine ⟨L.m,L.α,L.β,L.mAnalytic,L.αAnalytic,L.βAnalytic,?_⟩
  filter_upwards [L.physical] with z H zp
  obtain ⟨F,phase,m,a,b,_,_⟩:=H zp
  exact ⟨F.toNormalizedAdvancedPair,phase,m,a,b⟩

structure FullAnalyticIncomingSource (P:PhysicalWeylProblem) extends AnalyticIncomingSource P where
  h : Fin 2→ℂ→ℂ
  j : Fin 2→ℂ→ℂ
  hAnalytic : ∀i,AnalyticOnNhd ℂ (h i) growthHalfplane
  jAnalytic : ∀i,AnalyticOnNhd ℂ (j i) growthHalfplane
  metricTrace : ∀z (zp:0<z.re) i,
    MetricTrace z ((basis z zp).w i) (m i z) (h i z) (j i z)

/-- One holomorphic readout of a globally chosen compatible
normalized physical pair. This generic local-to-global step is
used for all five terminals, not just the source determinant. -/
theorem analytic_normalized_full_readout {P:PhysicalWeylProblem}
    {τ:ℝ→ℝ}
    (choosePair:∀z:ℂ,0<z.re→FullNormalizedPair P z)
    (phase:∀z hz,(choosePair z hz).phase=(fun r=>Complex.exp (z*(τ r:ℂ))))
    (read:∀{z:ℂ},FullNormalizedPair P z→Fin 2→ℂ)
    (germ:∀z:ℂ,0<z.re→Fin 2→ℂ→ℂ)
    (analytic:∀z hz i,AnalyticAt ℂ (germ z hz i) z)
    (unique:∀z (zn:z≠0) (H K:FullNormalizedPair P z),
      H.phase=K.phase→∀i,read H i=read K i)
    (matchLocal:∀z₀ hz₀,∀ᶠ z in 𝓝 z₀,0<z.re→∃H:FullNormalizedPair P z,
      H.phase=(fun r=>Complex.exp (z*(τ r:ℂ)))∧∀i,read H i=germ z₀ hz₀ i z)
    (i:Fin 2):
    AnalyticOnNhd ℂ (fun z:ℂ=>if hz:0<z.re then read (choosePair z hz) i else 0) growthHalfplane:=by
  intro z₀ hz₀
  apply (analytic z₀ hz₀ i).congr
  have pos:∀ᶠ z:ℂ in 𝓝 z₀,0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hz₀)
  filter_upwards [pos,matchLocal z₀ hz₀] with z hz H
  obtain ⟨F,phaseF,readF⟩:=H hz
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at hz;exact lt_irrefl _ hz
  simp only [dif_pos hz]
  exact ((unique z zn (choosePair z hz) F ((phase z hz).trans phaseF.symm) i).trans (readF i)).symm

def actual_analytic_full_incoming_from_local_normalized {P:PhysicalWeylProblem}
    (B:WeylBackground P) (τ:ℝ→ℝ)
    (families:∀z:ℂ,0<z.re→Nonempty (LocalFullNormalizedIncomingFamily P τ z)):
    FullAnalyticIncomingSource P:=by
  classical
  let L:=fun (z:ℂ) (hz:0<z.re)=>Classical.choice (families z hz)
  have ex (z:ℂ) (hz:0<z.re):∃H:FullNormalizedPair P z,
      H.phase=(fun r=>Complex.exp (z*(τ r:ℂ))):=by
    obtain ⟨H,phase,_⟩:=(L z hz).physical.self_of_nhds hz
    exact ⟨H,phase⟩
  let pair:=fun z hz=>(ex z hz).choose
  have phase (z:ℂ) (hz:0<z.re):(pair z hz).phase=(fun r=>Complex.exp (z*(τ r:ℂ))):=
    (ex z hz).choose_spec
  let m:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).m i else 0
  let α:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).α i else 0
  let β:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).β i else 0
  let h:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).h i else 0
  let j:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).j i else 0
  have zn(z:ℂ)(hz:0<z.re):z≠0:=by intro e;rw [e,Complex.zero_re] at hz;exact lt_irrefl _ hz
  have analytic (read:∀{z:ℂ},FullNormalizedPair P z→Fin 2→ℂ)
      (germ:∀z:ℂ,0<z.re→Fin 2→ℂ→ℂ)
      (ma:∀z hz i,AnalyticAt ℂ (germ z hz i) z)
      (cohere:∀z (zn:z≠0) (H K:FullNormalizedPair P z),H.phase=K.phase→∀i,read H i=read K i)
      (localRead:∀z₀ hz₀,∀ᶠ z in 𝓝 z₀,0<z.re→∃H:FullNormalizedPair P z,
        H.phase=(fun r=>Complex.exp (z*(τ r:ℂ)))∧∀i,read H i=germ z₀ hz₀ i z):
      ∀i,AnalyticOnNhd ℂ (fun z:ℂ=>if hz:0<z.re then read (pair z hz) i else 0) growthHalfplane:=
    fun i=>analytic_normalized_full_readout pair phase read germ ma cohere localRead i
  have ma:∀i,AnalyticOnNhd ℂ (m i) growthHalfplane:=by
    refine analytic (fun H=>H.m) (fun z hz=>(L z hz).m) (fun z hz=>(L z hz).mAnalytic) ?_ ?_
    · intro z zn H K phase i
      exact (full_normalized_pair_trace_unique B zn H K phase i).1
    · intro z hz
      filter_upwards [(L z hz).physical] with w e wp
      obtain ⟨H,phase,m,_,_,_,_⟩:=e wp
      exact ⟨H,phase,m⟩
  have aa:∀i,AnalyticOnNhd ℂ (α i) growthHalfplane:=by
    refine analytic (fun H=>H.α) (fun z hz=>(L z hz).α) (fun z hz=>(L z hz).αAnalytic) ?_ ?_
    · intro z zn H K phase i
      exact (full_normalized_pair_trace_unique B zn H K phase i).2.1
    · intro z hz
      filter_upwards [(L z hz).physical] with w e wp
      obtain ⟨H,phase,_,a,_,_,_⟩:=e wp
      exact ⟨H,phase,a⟩
  have ba:∀i,AnalyticOnNhd ℂ (β i) growthHalfplane:=by
    refine analytic (fun H=>H.β) (fun z hz=>(L z hz).β) (fun z hz=>(L z hz).βAnalytic) ?_ ?_
    · intro z zn H K phase i
      exact (full_normalized_pair_trace_unique B zn H K phase i).2.2.1
    · intro z hz
      filter_upwards [(L z hz).physical] with w e wp
      obtain ⟨H,phase,_,_,b,_,_⟩:=e wp
      exact ⟨H,phase,b⟩
  have ha:∀i,AnalyticOnNhd ℂ (h i) growthHalfplane:=by
    refine analytic (fun H=>H.h) (fun z hz=>(L z hz).h) (fun z hz=>(L z hz).hAnalytic) ?_ ?_
    · intro z zn H K phase i
      exact (full_normalized_pair_trace_unique B zn H K phase i).2.2.2.1
    · intro z hz
      filter_upwards [(L z hz).physical] with w e wp
      obtain ⟨H,phase,_,_,_,h,_⟩:=e wp
      exact ⟨H,phase,h⟩
  have ja:∀i,AnalyticOnNhd ℂ (j i) growthHalfplane:=by
    refine analytic (fun H=>H.j) (fun z hz=>(L z hz).j) (fun z hz=>(L z hz).jAnalytic) ?_ ?_
    · intro z zn H K phase i
      exact (full_normalized_pair_trace_unique B zn H K phase i).2.2.2.2
    · intro z hz
      filter_upwards [(L z hz).physical] with w e wp
      obtain ⟨H,phase,_,_,_,_,j⟩:=e wp
      exact ⟨H,phase,j⟩
  refine {toAnalyticIncomingSource:=⟨fun z hz=>(pair z hz).toNormalizedAdvancedPair.physicalBasis B (zn z hz),
      m,α,β,ma,aa,ba,?_,?_,?_⟩,h:=h,j:=j,hAnalytic:=ha,jAnalytic:=ja,metricTrace:=?_}
  · intro z hz i
    simp [m,hz,NormalizedAdvancedPair.physicalBasis]
  · intro z hz i
    simp [α,hz,NormalizedAdvancedPair.physicalBasis]
  · intro z hz i
    simp [β,hz,NormalizedAdvancedPair.physicalBasis]
  · intro z hz i
    simpa only [m,h,j,dif_pos hz,NormalizedAdvancedPair.physicalBasis] using (pair z hz).trace i

#print axioms full_normalized_pair_trace_unique
#print axioms actual_analytic_full_incoming_from_local_normalized
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
