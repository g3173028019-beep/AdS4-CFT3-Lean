import AdS4CFT3.ThermalHairPolarDynamicNormalizedIncomingBasis
import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Analytic source family constructed from physical normalized advanced seeds

Global analytic source readings are those of the genuinely
normalized advanced size/matter columns. Their independent
canonical state is *not* an additional analytic-family
assumption: it follows at every ordinary radius from
their normalized nonzero advanced tip amplitudes and
actual five-field IVP uniqueness. No global stability
or static continuation is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure NormalizedAnalyticAdvancedSource (P:PhysicalWeylProblem) where
  seeds : ∀z:ℂ,0<z.re→NormalizedAdvancedPair P z
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticOnNhd ℂ (m i) growthHalfplane
  αAnalytic : ∀i,AnalyticOnNhd ℂ (α i) growthHalfplane
  βAnalytic : ∀i,AnalyticOnNhd ℂ (β i) growthHalfplane
  mRead : ∀z (h:0<z.re) i,(seeds z h).m i=m i z
  αRead : ∀z (h:0<z.re) i,(seeds z h).α i=α i z
  βRead : ∀z (h:0<z.re) i,(seeds z h).β i=β i z

def NormalizedAnalyticAdvancedSource.toActualAnalyticSource {P:PhysicalWeylProblem}
    (B:WeylBackground P) (S:NormalizedAnalyticAdvancedSource P):AnalyticIncomingSource P where
  basis z h:=(S.seeds z h).physicalBasis B (by intro e;rw [e,Complex.zero_re] at h;exact lt_irrefl _ h)
  m:=S.m
  α:=S.α
  β:=S.β
  mAnalytic:=S.mAnalytic
  αAnalytic:=S.αAnalytic
  βAnalytic:=S.βAnalytic
  mRead:=S.mRead
  αRead:=S.αRead
  βRead:=S.βRead

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
