import AdS4CFT3.ThermalHairPolarDynamicActualNormalizedIncomingUniqueness
import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Globally analytic physical incoming source family from true overlapping local normalized pairs

Local analytic incoming bases centered at different
growing frequencies need not be chosen by one fixed
horizon aperture. If their physical regular advanced
normalizations and optical phase are the same, the
checked canonical-span uniqueness forces their source
entries to agree wherever the local neighborhoods
overlap. Choosing an actual normalized pair at each
growing frequency therefore gives a globally analytic
physical source family. This is a direct gluing theorem
for the actual normalized physical columns, not a
postulate of global analytic determinant data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure LocalNormalizedIncomingFamily (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z₀:ℂ) where
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticAt ℂ (m i) z₀
  αAnalytic : ∀i,AnalyticAt ℂ (α i) z₀
  βAnalytic : ∀i,AnalyticAt ℂ (β i) z₀
  physical : ∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→∃H:NormalizedAdvancedPair P z,
    H.phase=(fun r=>Complex.exp (z*(τ r:ℂ)))∧
    (∀i,H.m i=m i z)∧(∀i,H.α i=α i z)∧(∀i,H.β i=β i z)

def actual_analytic_incoming_from_local_normalized {P:PhysicalWeylProblem} (B:WeylBackground P)
    (τ:ℝ→ℝ)
    (families:∀z:ℂ,0<z.re→Nonempty (LocalNormalizedIncomingFamily P τ z)):
    AnalyticIncomingSource P:=by
  classical
  let L:=fun (z:ℂ) (hz:0<z.re)=>Classical.choice (families z hz)
  have existsPair(z:ℂ)(hz:0<z.re):∃H:NormalizedAdvancedPair P z,
      H.phase=(fun r=>Complex.exp (z*(τ r:ℂ))):=by
    obtain ⟨H,phase,_⟩:=(L z hz).physical.self_of_nhds hz
    exact ⟨H,phase⟩
  let pair:=fun (z:ℂ) (hz:0<z.re)=>(existsPair z hz).choose
  have normPhase(z:ℂ)(hz:0<z.re):(pair z hz).phase=(fun r=>Complex.exp (z*(τ r:ℂ))):=
    (existsPair z hz).choose_spec
  let m:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).m i else 0
  let α:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).α i else 0
  let β:=fun i:Fin 2=>fun z:ℂ=>if hz:0<z.re then (pair z hz).β i else 0
  have zn(z:ℂ)(hz:0<z.re):z≠0:=by intro e;rw [e,Complex.zero_re] at hz;exact lt_irrefl _ hz
  have agreement(z₀:ℂ)(hz₀:0<z₀.re):
      ∀ᶠ z:ℂ in 𝓝 z₀,∀i:Fin 2,
        m i z=(L z₀ hz₀).m i z∧α i z=(L z₀ hz₀).α i z∧β i z=(L z₀ hz₀).β i z:=by
    have pos:∀ᶠ z:ℂ in 𝓝 z₀,0<z.re:=Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hz₀)
    filter_upwards [(L z₀ hz₀).physical,pos] with z phys hz
    intro i
    obtain ⟨K,Kp,Km,Ka,Kb⟩:=phys hz
    have phase:(pair z hz).phase=K.phase:=(normPhase z hz).trans Kp.symm
    have E:=normalized_advanced_pair_source_unique_common_phase B (zn z hz) (pair z hz) K phase i
    simp only [m,α,β,dif_pos hz]
    exact ⟨E.1.trans (Km i),E.2.1.trans (Ka i),E.2.2.trans (Kb i)⟩
  have ma(i:Fin 2):AnalyticOnNhd ℂ (m i) growthHalfplane:=by
    intro z hz
    apply ((L z hz).mAnalytic i).congr
    filter_upwards [agreement z hz] with w h
    exact (h i).1.symm
  have aa(i:Fin 2):AnalyticOnNhd ℂ (α i) growthHalfplane:=by
    intro z hz
    apply ((L z hz).αAnalytic i).congr
    filter_upwards [agreement z hz] with w h
    exact (h i).2.1.symm
  have ba(i:Fin 2):AnalyticOnNhd ℂ (β i) growthHalfplane:=by
    intro z hz
    apply ((L z hz).βAnalytic i).congr
    filter_upwards [agreement z hz] with w h
    exact (h i).2.2.symm
  refine ⟨fun z hz=>(pair z hz).physicalBasis B (zn z hz),m,α,β,ma,aa,ba,?_,?_,?_⟩
  · intro z hz i
    simp [m,hz,NormalizedAdvancedPair.physicalBasis]
  · intro z hz i
    simp [α,hz,NormalizedAdvancedPair.physicalBasis]
  · intro z hz i
    simp [β,hz,NormalizedAdvancedPair.physicalBasis]

#print axioms actual_analytic_incoming_from_local_normalized
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
