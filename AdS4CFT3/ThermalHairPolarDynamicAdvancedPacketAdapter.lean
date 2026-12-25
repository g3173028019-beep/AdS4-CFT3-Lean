import AdS4CFT3.ThermalHairPolarDynamicNormalizedIncomingBasis

/-!
# Physical advanced regular seed to true strong-BF canonical packet

This adapter isolates exactly the endpoint data needed
from the archived globally holomorphic advanced source
construction. No mode completeness, independent canonical
state, or assumed scalar potential positivity is needed.
The tip coefficient limits belong to the actual background
and the regular advanced data belong to the actual wave.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure ReducedPhysicalTip (P:PhysicalWeylProblem) where
  D : ℂ
  k : ℂ
  p₀ : ℂ
  b₀ : ℂ
  lapse : Tendsto (realLift P.d) (𝓝[>]P.R) (𝓝 D)
  speed : Tendsto (realLift P.s) (𝓝[>]P.R) (𝓝 0)
  slope : Tendsto (realLift P.Z) (𝓝[>]P.R) (𝓝 k)
  grad : Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 p₀)
  force : Tendsto (realLift P.b) (𝓝[>]P.R) (𝓝 b₀)
  denominator : total P.R D 0 k p₀ P.g P.lam≠0
  exteriorSpeed : ∀ᶠ r in 𝓝[>]P.R,(realLift P.s) r≠0

structure AdvancedPhysicalColumn (P:PhysicalWeylProblem) (z m α β:ℂ) (w:ℝ→Cell)
    (phase:ℝ→ℂ) (a:ℝ→Advanced) (A:Advanced):Prop where
  onShell : OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
    (realLift P.M) P.g P.lam z w
  related : ∀ᶠ r in 𝓝[>]P.R,w r=stationary r (P.s r) z (phase r) (a r)
  tip : IngoingDataLimits P.R a A
  metric : ∃h j:ℂ,MetricTrace z w m h j
  BF : BFPacket (dynBFLog P.mu) dynBFWeight (realLift P.s) w α β

theorem AdvancedPhysicalColumn.incomingPacket {P:PhysicalWeylProblem} (T:ReducedPhysicalTip P)
    {z m α β:ℂ} (zn:z≠0) {w:ℝ→Cell} {phase:ℝ→ℂ} {a:ℝ→Advanced} {A:Advanced}
    (decay:Tendsto phase (𝓝[>]P.R) (𝓝 0))
    (W:AdvancedPhysicalColumn P z m α β w phase a A):IncomingPacket P z m α β w:=
  ⟨W.onShell,actual_reduced_ingoing_phase_zero T.lapse T.speed T.slope T.grad T.force T.denominator
    T.exteriorSpeed zn decay W.tip W.related,W.metric,W.BF⟩

def normalized_advanced_pair_of_columns {P:PhysicalWeylProblem} (T:ReducedPhysicalTip P)
    {z:ℂ} (zn:z≠0)
    (w:Fin 2→ℝ→Cell) (m α β:Fin 2→ℂ)
    (phase:ℝ→ℂ) (nonzero:∀ᶠ r in 𝓝[>]P.R,phase r≠0)
    (decay:Tendsto phase (𝓝[>]P.R) (𝓝 0))
    (adv:Fin 2→ℝ→Advanced) (A:Fin 2→Advanced)
    (W:∀i,AdvancedPhysicalColumn P z (m i) (α i) (β i) (w i) phase (adv i) (A i))
    (c₀:(A 0).size=1) (c₁:(A 1).size=0)
    (v₀:(A 0).matter=0) (v₁:(A 1).matter=1):NormalizedAdvancedPair P z where
  w:=w
  m:=m
  α:=α
  β:=β
  packet i:=(W i).incomingPacket T zn decay
  phase:=phase
  phaseNonzero:=nonzero
  adv:=adv
  related i:=(W i).related
  firstSize:=c₀ ▸ (W 0).tip.size
  secondSize:=c₁ ▸ (W 1).tip.size
  firstMatter:=v₀ ▸ (W 0).tip.matter
  secondMatter:=v₁ ▸ (W 1).tip.matter

#print axioms AdvancedPhysicalColumn.incomingPacket
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
