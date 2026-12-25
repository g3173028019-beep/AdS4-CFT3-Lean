import AdS4CFT3.ThermalHairPolarDynamicIncomingPackets
import AdS4CFT3.ThermalHairPolarDynamicReducedIngoingDecay

/-!
# Actual normalized advanced size/matter seeds span the canonical incoming plane

The independent horizon normalization is physical:
regular advanced size and scalar matter data (1,0) and
(0,1). It does not assert that singular stationary
values are nonzero at the tip. If a linear combination
of the two true columns had zero ordinary canonical state,
original IVP uniqueness would make the whole original
wave zero, and division by the nonzero common incoming
phase recovers both normalization coefficients at the
true regular advanced tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure NormalizedAdvancedPair (P:PhysicalWeylProblem) (z:ℂ) where
  w : Fin 2→ℝ→Cell
  m : Fin 2→ℂ
  α : Fin 2→ℂ
  β : Fin 2→ℂ
  packet : ∀i,IncomingPacket P z (m i) (α i) (β i) (w i)
  phase : ℝ→ℂ
  phaseNonzero : ∀ᶠ r in 𝓝[>]P.R,phase r≠0
  adv : Fin 2→ℝ→Advanced
  related : ∀i,∀ᶠ r in 𝓝[>]P.R,w i r=stationary r (P.s r) z (phase r) (adv i r)
  firstSize : Tendsto (fun r=>(adv 0 r).size) (𝓝[>]P.R) (𝓝 1)
  secondSize : Tendsto (fun r=>(adv 1 r).size) (𝓝[>]P.R) (𝓝 0)
  firstMatter : Tendsto (fun r=>(adv 0 r).matter) (𝓝[>]P.R) (𝓝 0)
  secondMatter : Tendsto (fun r=>(adv 1 r).matter) (𝓝[>]P.R) (𝓝 1)

theorem NormalizedAdvancedPair.coefficients_zero_of_wave_zero {P:PhysicalWeylProblem} {z:ℂ}
    (H:NormalizedAdvancedPair P z) {a b:ℂ}
    (W:∀r>P.R,waveCombine a b (H.w 0) (H.w 1) r=0):a=0∧b=0:=by
  have size:∀ᶠ r in 𝓝[>]P.R,a*(H.adv 0 r).size+b*(H.adv 1 r).size=0:=by
    filter_upwards [H.phaseNonzero,H.related 0,H.related 1,self_mem_nhdsWithin] with r n e f hr
    have Z:=congrArg (fun v:Cell=>v 2) (W r hr)
    dsimp [waveCombine,cellCombine] at Z
    rw [e,f] at Z
    change a*(H.phase r*(H.adv 0 r).size)+b*(H.phase r*(H.adv 1 r).size)=0 at Z
    have eq:H.phase r*(a*(H.adv 0 r).size+b*(H.adv 1 r).size)=0:=by linear_combination Z
    exact (mul_eq_zero.mp eq).resolve_left n
  have mat:∀ᶠ r in 𝓝[>]P.R,a*(H.adv 0 r).matter+b*(H.adv 1 r).matter=0:=by
    filter_upwards [H.phaseNonzero,H.related 0,H.related 1,self_mem_nhdsWithin] with r n e f hr
    have Z:=congrArg (fun v:Cell=>v 3) (W r hr)
    dsimp [waveCombine,cellCombine] at Z
    rw [e,f] at Z
    change a*(H.phase r*(H.adv 0 r).matter)+b*(H.phase r*(H.adv 1 r).matter)=0 at Z
    have eq:H.phase r*(a*(H.adv 0 r).matter+b*(H.adv 1 r).matter)=0:=by linear_combination Z
    exact (mul_eq_zero.mp eq).resolve_left n
  have S:Tendsto (fun r=>a*(H.adv 0 r).size+b*(H.adv 1 r).size) (𝓝[>]P.R) (𝓝 a):=by
    simpa only [mul_one,mul_zero,add_zero] using (H.firstSize.const_mul a).add (H.secondSize.const_mul b)
  have M:Tendsto (fun r=>a*(H.adv 0 r).matter+b*(H.adv 1 r).matter) (𝓝[>]P.R) (𝓝 b):=by
    simpa only [mul_one,mul_zero,zero_add] using (H.firstMatter.const_mul a).add (H.secondMatter.const_mul b)
  have Sz:Tendsto (fun r=>a*(H.adv 0 r).size+b*(H.adv 1 r).size) (𝓝[>]P.R) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [size] with r h
    exact h.symm
  have Mz:Tendsto (fun r=>a*(H.adv 0 r).matter+b*(H.adv 1 r).matter) (𝓝[>]P.R) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [mat] with r h
    exact h.symm
  exact ⟨tendsto_nhds_unique S Sz,tendsto_nhds_unique M Mz⟩


#print axioms NormalizedAdvancedPair.coefficients_zero_of_wave_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
