import AdS4CFT3.ThermalHairHomogeneousCombinedScalarSpectrumCore
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticGrowthSpectrum
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCompactPolarSpectrum

/-! # Joint exceptional/nonexceptional compact scalar-harmonic growth spectrum

The constant scalar harmonic is governed by its own actual homogeneous
Einstein–KG equations, not by taking λ→0 through a chart that divides
by λ. The positive compact harmonics use the actual coupled polar
source determinant. On a single original physical radial background
and its canonical optical time, combine these disjoint labeled
spectra for any fixed real Robin coupling or Dirichlet condition.
Both full scalar-harmonic growth sets are finite, and their union is
separated uniformly from the static end and from infinite frequency.
The statement does not say that either spectrum is empty.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.StaticFrequency
open Polar.Frequency

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)

include C A
theorem actual_joint_scalar_harmonic_growth_spectrum {ι:Type*} (K:CompactHarmonicSpectrum ι) (κ:ℝ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let Gd:=combinedScalarHarmonicGrowth (physicalHomogeneousDirichletGrowth P C.τ)
      {q : ι × ℂ | 0<q.2.re∧¬DirichletFree (P.withHarmonic (K.eigenvalue q.1)) q.2}
    let Gr:=combinedScalarHarmonicGrowth (physicalHomogeneousRobinGrowth P C.τ κ)
      {q : ι × ℂ | 0<q.2.re∧RealRobinMode (P.withHarmonic (K.eigenvalue q.1)) κ q.2}
    Gd.Finite∧Gr.Finite∧∃e b:ℝ,0<e∧0<b∧∀q∈Gd∪Gr,e≤‖q.2‖∧‖q.2‖<b:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let D0:=physicalHomogeneousDirichletGrowth P C.τ
  let R0:=physicalHomogeneousRobinGrowth P C.τ κ
  let Dp: Set (ι × ℂ):={q |0<q.2.re∧¬DirichletFree (P.withHarmonic (K.eigenvalue q.1)) q.2}
  let Rp: Set (ι × ℂ):={q |0<q.2.re∧RealRobinMode (P.withHarmonic (K.eigenvalue q.1)) κ q.2}
  obtain ⟨FD,FR,e,b,ep,bp,H⟩:=C.actual_homogeneous_physical_spectrum κ
  obtain ⟨FP,FQ,d,dp,J⟩:=C.actual_compact_polar_growth_spectrum A K κ
  have Fd: (combinedScalarHarmonicGrowth D0 Dp).Finite:=combinedScalarHarmonicGrowth_finite FD FP
  have Fr: (combinedScalarHarmonicGrowth R0 Rp).Finite:=combinedScalarHarmonicGrowth_finite FR FQ
  obtain ⟨B,Bp,HB⟩:=combined_finite_frequency_bound (Fd.union Fr)
  have hD0:∀z∈D0,e≤‖z‖:=fun z hz=>(H z (Or.inl hz)).2.1.trans (Complex.re_le_norm _)
  have hR0:∀z∈R0,e≤‖z‖:=fun z hz=>(H z (Or.inr hz)).2.1.trans (Complex.re_le_norm _)
  have hDp:∀q∈Dp,d≤‖q.2‖:=by
    intro q hq
    exact le_of_not_gt (fun small=>hq.2 (J q.1 q.2 hq.1 small).1)
  have hRp:∀q∈Rp,d≤‖q.2‖:=by
    intro q hq
    exact le_of_not_gt (fun small=>(J q.1 q.2 hq.1 small).2 hq.2)
  refine ⟨Fd,Fr,min e d,B,lt_min ep dp,Bp,?_⟩
  intro q hq
  refine ⟨?_,HB q hq⟩
  rcases hq with hq|hq
  · exact combinedScalarHarmonicGrowth_gap hD0 hDp q hq
  · exact combinedScalarHarmonicGrowth_gap hR0 hRp q hq

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_joint_scalar_harmonic_growth_spectrum
end AdS4CFT3.Scalar.Thermal.Homogeneous
