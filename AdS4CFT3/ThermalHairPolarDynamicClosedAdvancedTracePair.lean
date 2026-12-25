import AdS4CFT3.ThermalHairPolarDynamicFullNormalizedTraceGlue
import AdS4CFT3.ThermalHairPolarDynamicAdvancedPacketAdapter

/-!
# Full regular advanced normalized physical columns on the closed half-plane

The physical decaying canonical plane is appropriate only for Re z>0.
For a nonzero pure-imaginary Laplace frequency the optical phase instead
has unit modulus. The actual regular advanced variables (size, matter,
shift, scalar normal, lapse, volume normal) retain ordinary tip limits,
and the exact off-diagonal original Einstein slope is transferred with
them. This closed-half-plane representation can be converted back to the
growing canonical pair whenever the phase actually decays; no unphysical
vanishing condition is imposed at nonzero real Lorentzian frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure FullRegularAdvancedColumn (P:PhysicalWeylProblem) (z m α β h j:ℂ)
    (w:ℝ→Cell) (phase:ℝ→ℂ) (a:ℝ→Advanced) (A:Advanced):Prop where
  physical : AdvancedPhysicalColumn P z m α β w phase a A
  metricTrace : MetricTrace z w m h j
  volumeNormal : Tendsto (fun r=>(a r).volumeJet) (𝓝[>]P.R) (𝓝 A.volumeJet)
  slope : ∀ᶠ r:ℝ in 𝓝[>]P.R,
    offSlope r (P.d r) (P.s r) (P.Z r) (P.p r) P.g P.lam z (w r)=
      sizeNormal (P.s r) z (phase r) (a r)

structure FullRegularAdvancedPair (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z:ℂ) where
  w : Fin 2→ℝ→Cell
  m : Fin 2→ℂ
  α : Fin 2→ℂ
  β : Fin 2→ℂ
  h : Fin 2→ℂ
  j : Fin 2→ℂ
  a : Fin 2→ℝ→Advanced
  tip : Fin 2→Advanced
  columns : ∀i,FullRegularAdvancedColumn P z (m i) (α i) (β i) (h i) (j i)
    (w i) (fun r=>Complex.exp (z*(τ r:ℂ))) (a i) (tip i)
  firstSize : (tip 0).size=1
  secondSize : (tip 1).size=0
  firstMatter : (tip 0).matter=0
  secondMatter : (tip 1).matter=1

def FullRegularAdvancedPair.toFullNormalizedPair {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z:ℂ}
    (H:FullRegularAdvancedPair P τ z) (T:ReducedPhysicalTip P)
    (zn:z≠0) (decay:Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]P.R) (𝓝 0)):
    FullNormalizedPair P z:=
  ⟨normalized_advanced_pair_of_columns T zn H.w H.m H.α H.β
    (fun r=>Complex.exp (z*(τ r:ℂ))) (Eventually.of_forall fun r=>Complex.exp_ne_zero _)
    decay H.a H.tip (fun i=>(H.columns i).physical)
    H.firstSize H.secondSize H.firstMatter H.secondMatter,
    H.h,H.j,(fun i=>(H.columns i).metricTrace)⟩

structure LocalFullRegularAdvancedFamily (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z₀:ℂ) where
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
  physical : ∀ᶠ z:ℂ in 𝓝 z₀,0≤z.re→z≠0→∃H:FullRegularAdvancedPair P τ z,
    (∀i,H.m i=m i z)∧(∀i,H.α i=α i z)∧(∀i,H.β i=β i z)∧
    (∀i,H.h i=h i z)∧(∀i,H.j i=j i z)

def LocalFullRegularAdvancedFamily.toGrowingFamily {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z₀:ℂ}
    (L:LocalFullRegularAdvancedFamily P τ z₀) (T:ReducedPhysicalTip P)
    (phaseDecay:∀z:ℂ,0<z.re→Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]P.R) (𝓝 0)):
    LocalFullNormalizedIncomingFamily P τ z₀:=by
  refine ⟨L.m,L.α,L.β,L.h,L.j,L.mAnalytic,L.αAnalytic,L.βAnalytic,L.hAnalytic,L.jAnalytic,?_⟩
  filter_upwards [L.physical] with z H zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  obtain ⟨N,m,a,b,h,j⟩:=H zp.le zn
  exact ⟨N.toFullNormalizedPair T zn (phaseDecay z zp),rfl,m,a,b,h,j⟩

#print axioms LocalFullRegularAdvancedFamily.toGrowingFamily
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
