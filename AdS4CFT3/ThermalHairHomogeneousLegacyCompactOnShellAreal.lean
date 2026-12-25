import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellRows

/-! # Original real areal equilibrium from a moving compact on-shell branch

At every fixed exterior areal radius, nearby parameters
remain exterior and their compact coordinate remains in
(0,1). The exact compact-coordinate equations then give
the genuine mass, lapse, momentum and scalar ODEs of the
original areal chart. The independent compact-profile
ordinary first jets proved above supply the weak
nonlinear family input without assuming joint C².
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace LegacyCompactOnShellFamily
variable {γ t:ℝ} {V v1 v2:ℝ→ℝ} {R:ℝ→ℝ}
    {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (C:LegacyCompactOnShellFamily γ t V v1 v2 R m χ φ P dm dχ dφ dP)
include C

theorem nearby_compact_exterior {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    ∀ᶠ s in 𝓝 t,0<R s∧R s<r∧physicalArealCompactCoordinate (R s) r∈Ioo (0:ℝ) 1:=by
  filter_upwards [D.eventually (Ioi_mem_nhds Rp),D.eventually (Iio_mem_nhds hr)] with s rs sr
  exact ⟨rs,sr,physicalArealCompact_mem rs sr⟩

theorem actual_mass_ode {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    ∀ᶠ s in 𝓝 t,deriv (qBFFamilySlice (legacyCompactChart R m) s) r=
      γ*r^2*(qBFMetricBlack (legacyCompactChart R m) s r*
        (deriv (qBFFamilySlice (legacyCompactChart R φ) s) r)^2/2+V (legacyCompactChart R φ (s,r))) :=by
  filter_upwards [C.nearby_compact_exterior D Rp hr,C.mass.radial,C.scalar.radial,C.equations] with s H M F E
  let u:=physicalArealCompactCoordinate (R s) r
  have ru:=legacyCompactInverseAreal_pullback H.1 (Rp.trans hr)
  have U:=legacyCompactArealRadial_jet (R:=R s) (Rp.trans hr).ne'
  have m1:deriv (qBFFamilySlice (legacyCompactChart R m) s) r=dm s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (m s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((M u H.2.2).comp r U).deriv
  have f1:deriv (qBFFamilySlice (legacyCompactChart R φ) s) r=dφ s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (φ s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((F u H.2.2).comp r U).deriv
  rw [m1,f1]
  have J:=E.mass u H.2.2
  dsimp only at J
  rw [ru] at J
  exact J

theorem actual_lapse_ode {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    ∀ᶠ s in 𝓝 t,deriv (qBFFamilySlice (legacyCompactChart R χ) s) r=
      -(γ*r)*(deriv (qBFFamilySlice (legacyCompactChart R φ) s) r)^2:=by
  filter_upwards [C.nearby_compact_exterior D Rp hr,C.lapse.radial,C.scalar.radial,C.equations] with s H M F E
  let u:=physicalArealCompactCoordinate (R s) r
  have ru:=legacyCompactInverseAreal_pullback H.1 (Rp.trans hr)
  have U:=legacyCompactArealRadial_jet (R:=R s) (Rp.trans hr).ne'
  have m1:deriv (qBFFamilySlice (legacyCompactChart R χ) s) r=dχ s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (χ s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((M u H.2.2).comp r U).deriv
  have f1:deriv (qBFFamilySlice (legacyCompactChart R φ) s) r=dφ s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (φ s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((F u H.2.2).comp r U).deriv
  rw [m1,f1]
  have J:=E.lapse u H.2.2
  dsimp only at J
  rw [ru] at J
  exact J

theorem actual_momentum_ode {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    ∀ᶠ s in 𝓝 t,legacyCompactChart R P (s,r)=
      qBFMetricLapse (legacyCompactChart R χ) s r*r^2*qBFMetricBlack (legacyCompactChart R m) s r*
        deriv (qBFFamilySlice (legacyCompactChart R φ) s) r:=by
  filter_upwards [C.nearby_compact_exterior D Rp hr,C.scalar.radial,C.equations] with s H F E
  let u:=physicalArealCompactCoordinate (R s) r
  have ru:=legacyCompactInverseAreal_pullback H.1 (Rp.trans hr)
  have U:=legacyCompactArealRadial_jet (R:=R s) (Rp.trans hr).ne'
  have f1:deriv (qBFFamilySlice (legacyCompactChart R φ) s) r=dφ s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (φ s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((F u H.2.2).comp r U).deriv
  rw [f1]
  have J:=E.momentum u H.2.2
  dsimp only at J
  rw [ru] at J
  exact J

theorem actual_kg_ode {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    ∀ᶠ s in 𝓝 t,deriv (qBFFamilySlice (legacyCompactChart R P) s) r=
      qBFMetricLapse (legacyCompactChart R χ) s r*r^2*v1 (legacyCompactChart R φ (s,r)):=by
  filter_upwards [C.nearby_compact_exterior D Rp hr,C.momentum.radial,C.equations] with s H M E
  let u:=physicalArealCompactCoordinate (R s) r
  have ru:=legacyCompactInverseAreal_pullback H.1 (Rp.trans hr)
  have U:=legacyCompactArealRadial_jet (R:=R s) (Rp.trans hr).ne'
  have p1:deriv (qBFFamilySlice (legacyCompactChart R P) s) r=dP s u*legacyCompactArealRadial (R s) r:=
    by
      change deriv (P s ∘ physicalArealCompactCoordinate (R s)) r=_
      exact ((M u H.2.2).comp r U).deriv
  rw [p1]
  have J:=E.kg u H.2.2
  dsimp only at J
  rw [ru] at J
  exact J

theorem actual_weak_areal_equilibria {δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t):
    LegacyUniformArealEquilibria (R t) γ t V v1 v2
      (legacyCompactChart R m) (legacyCompactChart R χ)
      (legacyCompactChart R φ) (legacyCompactChart R P):=
  ⟨Rp,C.mass.actual_areal_ordinary_first_jet D Rp,C.lapse.actual_areal_ordinary_first_jet D Rp,
    C.scalar.actual_areal_ordinary_first_jet D Rp,C.momentum.actual_areal_ordinary_first_jet D Rp,
    fun r hr=>C.actual_scalar_radial_second Rp hr,
    fun r hr=>C.potential _ (physicalArealCompact_mem Rp hr),
    fun r hr=>C.force _ (physicalArealCompact_mem Rp hr),
    fun r hr=>C.actual_mass_ode D.continuousAt Rp hr,
    fun r hr=>C.actual_lapse_ode D.continuousAt Rp hr,
    fun r hr=>C.actual_momentum_ode D.continuousAt Rp hr,
    fun r hr=>C.actual_kg_ode D.continuousAt Rp hr⟩

end LegacyCompactOnShellFamily

#print axioms LegacyCompactOnShellFamily.actual_weak_areal_equilibria
end AdS4CFT3.Scalar.Thermal.Homogeneous
