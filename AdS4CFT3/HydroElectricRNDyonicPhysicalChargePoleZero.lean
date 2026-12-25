import AdS4CFT3.HydroElectricRNDyonicDimensionfulChargeAnnulus
/-!
# Scheme-independent physical pole, zero and every finite stress limit

This corollary speaks in dimensional detector data, not master-field
coordinates. The boundary energy counterterm may depend analytically
on k² and ω, and the experiment may rescale its energy response by any
analytic, locally nonzero factor. Neither can remove the genuine
pole-skipping singularity in the charged thermal neighbourhood.
-/
noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open Longitudinal.MagneticCrossing
open RN.Lab (chargeParameter physicalStar)

theorem measured_zero_pole:
    ∀ᶠa in 𝓝 (3/5:ℝ),∀ h n b:ℝ,0<h→chargeParameter h n b=a→∀ θ δ:Param→ℂ,
      AnalyticAt ℂ θ (physicalStar h n b)→AnalyticAt ℂ δ (physicalStar h n b)→θ (physicalStar h n b)≠0→
      let F:=normalize (measuredDyonic h n b) θ δ
      ∃g:Normal F (physicalStar h n b),∀s:ℂ,
        ∀ᶠt in 𝓝 (0:ℂ),F (g.inverse (t,0))=(t,0) ∧
          F (g.inverse (0,t))=(0,t) ∧ F (g.inverse (s*t,t))=(s*t,t):=by
  filter_upwards [physical_annulus] with a field;intro h n b pos norm θ δ t d nz
  obtain ⟨G⟩:=field h n b pos norm
  obtain ⟨g⟩:=G.contact t d nz
  refine ⟨g,?_⟩;intro s
  obtain ⟨_,_,_,_,_,_,e⟩:=readout g s
  exact e.mono (fun _ a=>⟨a.2.1,a.1,a.2.2⟩)

theorem no_continuous_energy:
    ∀ᶠa in 𝓝 (3/5:ℝ),∀ h n b:ℝ,0<h→chargeParameter h n b=a→∀ θ δ:Param→ℂ,
      AnalyticAt ℂ θ (physicalStar h n b)→AnalyticAt ℂ δ (physicalStar h n b)→θ (physicalStar h n b)≠0→
      let p:=physicalStar h n b;let F:=normalize (measuredDyonic h n b) θ δ
      ∀v:Param→ℂ,(∀ᶠx in 𝓝 p,(F x).2≠0→v x=(F x).1/(F x).2)→¬ContinuousAt v p:=by
  filter_upwards [physical_annulus] with a field
  intro h n b hp q θ δ t d nz
  obtain ⟨G⟩:=field h n b hp q
  obtain ⟨g⟩:=G.contact t d nz
  dsimp only;intro v obs;exact no_completion g obs

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
