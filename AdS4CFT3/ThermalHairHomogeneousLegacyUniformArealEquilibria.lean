import AdS4CFT3.ThermalHairHomogeneousArealOrdinaryFirstJet
import AdS4CFT3.ThermalHairJacobiOnShell

/-! # Original nonlinear real Einstein--KG family with only uniform first radial-profile variation

Use the literal original hyperbolic blackening F=r²−1−2m/r
and D=exp(−χ). Every input equation is the actual nonlinear
areal mass/lapse/momentum/Klein–Gordon equation. Instead of a
joint C² parameter-spatial chart, require the ordinary mixed
first jets. Genuine uniform differentiability of the radial
profiles on each exterior window supplies these jets, as can a
proven mixed-derivative theorem in a moving compact chart. The base
radial scalar is C² only in the ordinary radial sense. This
is the input structure appropriate for a first-order
Banach-parametrized family of static saddles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

structure LegacyUniformArealEquilibria (R γ t:ℝ) (V v1 v2:ℝ→ℝ)
    (m χ φ p:QBFArealChart→ℝ) : Prop where
  radius : 0<R
  massJet : ArealFamilyOrdinaryFirstJet R t (qBFFamilySlice m)
  lapseJet : ArealFamilyOrdinaryFirstJet R t (qBFFamilySlice χ)
  scalarJet : ArealFamilyOrdinaryFirstJet R t (qBFFamilySlice φ)
  momentumJet : ArealFamilyOrdinaryFirstJet R t (qBFFamilySlice p)
  scalarRadial2 : ∀r>R,DifferentiableAt ℝ (deriv (qBFFamilySlice φ t)) r
  potential : ∀r>R,HasDerivAt V (v1 (φ (t,r))) (φ (t,r))
  force : ∀r>R,HasDerivAt v1 (v2 (φ (t,r))) (φ (t,r))
  mass : ∀r>R,∀ᶠ s in 𝓝 t,
    deriv (qBFFamilySlice m s) r=
      γ*r^2*(qBFMetricBlack m s r*(deriv (qBFFamilySlice φ s) r)^2/2+V (φ (s,r)))
  lapse : ∀r>R,∀ᶠ s in 𝓝 t,
    deriv (qBFFamilySlice χ s) r=-(γ*r)*(deriv (qBFFamilySlice φ s) r)^2
  momentum : ∀r>R,∀ᶠ s in 𝓝 t,
    p (s,r)=qBFMetricLapse χ s r*r^2*qBFMetricBlack m s r*deriv (qBFFamilySlice φ s) r
  kg : ∀r>R,∀ᶠ s in 𝓝 t,
    deriv (qBFFamilySlice p s) r=qBFMetricLapse χ s r*r^2*v1 (φ (s,r))

def legacyUniformVariation (f:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  uniformFamilyVariation (qBFFamilySlice f) t r

namespace LegacyUniformArealEquilibria
variable {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t V v1 v2 m χ φ p)
include A

theorem background :
    QBFJacobiBackground R γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))):=by
  constructor
  · intro r hr
    apply (A.lapseJet.fixed_radial_jet hr).hasDerivAt.neg.exp.congr_deriv
    rw [(A.lapse r hr).self_of_nhds]
    change Real.exp (-(χ (t,r)))*(-(-(γ*r)*(deriv (qBFFamilySlice φ t) r)^2))=_
    unfold qBFMetricLapse
    ring
  · exact A.scalarRadial2
  · intro r hr
    have P:HasDerivAt (qBFFamilySlice p t) (qBFMetricLapse χ t r*r^2*v1 (φ (t,r))) r:=
      (A.momentumJet.fixed_radial_jet hr).hasDerivAt.congr_deriv ((A.kg r hr).self_of_nhds)
    apply P.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (A.momentum x hx).self_of_nhds.symm

theorem black_parameter {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>qBFMetricBlack m s r) (-(2*legacyUniformVariation m t r/r)) t:=by
  unfold qBFMetricBlack
  simpa only [legacyUniformVariation,qBFFamilySlice,neg_mul] using
    (((A.massJet.parameter_jet hr).const_mul 2).div_const r).const_sub (r^2-1)

theorem lapse_parameter {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>qBFMetricLapse χ s r) (-(qBFMetricLapse χ t r*legacyUniformVariation χ t r)) t:=by
  apply (A.lapseJet.parameter_jet hr).neg.exp.congr_deriv
  unfold qBFMetricLapse legacyUniformVariation qBFFamilySlice
  simp [mul_comm]

end LegacyUniformArealEquilibria

#print axioms LegacyUniformArealEquilibria.background
end AdS4CFT3.Scalar.Thermal.Homogeneous
