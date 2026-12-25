import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Global real Robin coupling order on a physical Dirichlet-free band

For the same actual finite-haired background and compact
harmonic, stronger κ means smaller growing exponent on
each genuine pole-free Weyl band. This compares the
actual nonzero homogeneous modes at two distinct boundary
couplings, not merely formal source matrix entries.
It does not compare roots across intervening poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set

theorem PhysicalWeylBand.actual_robin_coupling_orders_exponents {P:PhysicalWeylProblem}
    (B:WeylBackground P) {a b:ℝ} {f:ℂ→ℂ} (W:PhysicalWeylBand P a b f)
    {κ₁ κ₂ x y:ℝ} (h:κ₁<κ₂)
    (hx:x∈Ioo a b) (hy:y∈Ioo a b)
    (X:RealRobinMode P κ₁ (x:ℂ)) (Y:RealRobinMode P κ₂ (y:ℂ)):
    y<x:=by
  have xeq: (f (x:ℂ)).re=κ₁:=(W.robin_iff B hx).mp X
  have yeq: (f (y:ℂ)).re=κ₂:=(W.robin_iff B hy).mp Y
  have anti:=W.strict_antitone B
  by_contra! e
  have order: (f (y:ℂ)).re≤(f (x:ℂ)).re:=anti.antitoneOn hx hy e
  rw [xeq,yeq] at order
  exact h.not_ge order

theorem AnalyticIncomingSource.actual_robin_coupling_order {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) {a b:ℝ}
    (ap:0≤a) (ab:a<b)
    (free:∀r∈Ioo a b,C.dirichletDet (r:ℂ)≠0)
    {κ₁ κ₂ x y:ℝ} (h:κ₁<κ₂)
    (hx:x∈Ioo a b) (hy:y∈Ioo a b)
    (X:RealRobinMode P κ₁ (x:ℂ)) (Y:RealRobinMode P κ₂ (y:ℂ)):y<x:=
  (C.actual_weyl_band B ap ab free).actual_robin_coupling_orders_exponents B h hx hy X Y

#print axioms AnalyticIncomingSource.actual_robin_coupling_order
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
