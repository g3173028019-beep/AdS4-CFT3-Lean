import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellRows
import AdS4CFT3.ThermalHairHomogeneousCompactPhysicalWeightAlgebra

/-! # Exact compact weighted envelopes imply the physical small-hair criterion

The historical compact family uses u=(R/r)². For R near one,
the uniform compact weights √u m, φ/√u and √u φ_u control
the physical areal quantities m/r, φ, r²φ_r and rV′.
These exact readouts do not assume a separate weighted physical
radial profile convergence. In particular small weighted compact
Banach profiles suffice for the actual homogeneous stability
region once the fixed-entropy physical scalar curvature has
the stable sign.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem compact_weighted_physical_gradient_readout
    {R:ℝ→ℝ} {φ:ℝ→ℝ→ℝ} {s r:ℝ} (Rp:0<R s) (rr:R s<r)
    (D:DifferentiableAt ℝ (φ s) (physicalArealCompactCoordinate (R s) r)):
    let u:=physicalArealCompactCoordinate (R s) r
    r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r=
      -2*R s*Real.sqrt u*deriv (φ s) u:=by
  dsimp only
  have rp:=Rp.trans rr
  have E:=D.hasDerivAt.comp r (legacyCompactArealRadial_jet (R:=R s) rp.ne')
  change HasDerivAt (qBFFamilySlice (legacyCompactChart R φ) s) _ r at E
  rw [E.deriv]
  unfold legacyCompactArealRadial physicalArealCompactCoordinate
  rw [Real.sqrt_sq (div_nonneg Rp.le rp.le)]
  field_simp [rp.ne'] <;> ring

theorem compact_weighted_bounds_to_physical_small_hair
    {R:ℝ→ℝ} {m φ:ℝ→ℝ→ℝ} {s h δ:ℝ} (hp:0≤h) (dp:0≤δ)
    (RL:1/2≤R s) (RH:R s≤2)
    (D:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (φ s) u)
    (mass:∀u∈Ioo (0:ℝ) 1,|Real.sqrt u*m s u|≤δ)
    (value:∀u∈Ioo (0:ℝ) 1,|φ s u/Real.sqrt u|≤δ)
    (gradient:∀u∈Ioo (0:ℝ) 1,|Real.sqrt u*deriv (φ s) u|≤δ):
    ∀r>R s,
      |(legacyCompactChart R m) (s,r)/r|≤compactToPhysicalSmallHairEnvelope h δ∧
      |(legacyCompactChart R φ) (s,r)|≤compactToPhysicalSmallHairEnvelope h δ∧
      |r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r|≤compactToPhysicalSmallHairEnvelope h δ∧
      |r*qBFQuarticForce h ((legacyCompactChart R φ) (s,r))|≤compactToPhysicalSmallHairEnvelope h δ:=by
  intro r rr
  have Rp:0<R s:=by linarith
  have rp:=Rp.trans rr
  let u:=physicalArealCompactCoordinate (R s) r
  have U:u∈Ioo (0:ℝ) 1:=physicalArealCompact_mem Rp rr
  have eqs:Real.sqrt u=R s/r:=by dsimp [u,physicalArealCompactCoordinate];rw [Real.sqrt_sq (div_nonneg Rp.le rp.le)]
  have pEq:=compact_weighted_physical_gradient_readout Rp rr (D u U)
  change |m s u/r|≤_∧|φ s u|≤_∧_∧|r*qBFQuarticForce h (φ s u)|≤_
  unfold qBFQuarticForce
  exact compact_weighted_bound_algebra hp dp RL RH rr U.1 U.2.le eqs pEq (mass u U) (value u U) (gradient u U)


#print axioms compact_weighted_bounds_to_physical_small_hair
end AdS4CFT3.Scalar.Thermal.Homogeneous
