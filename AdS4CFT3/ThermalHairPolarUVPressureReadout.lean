import AdS4CFT3.ThermalHairPolarUVCutoffPressure
import AdS4CFT3.ThermalHairPolarOrderedMomentumStress

/-!
# The canonical pressure limit, including the finite BF source contact

A genuine finite-cutoff equation controls the pressure itself without
assuming that its separate bare terms have finite limits. Unlike the
energy deduced from the time Codazzi equation, this formula divides by
no frequency, so also applies to a static nonuniform perturbation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter Hamilton
open scoped Topology

def pressureLimit (γ lam : ℝ) (z mShear current backgroundBeta source : ℂ) :=
  (1+(lam:ℂ)/2)*mShear-z*current+2*(γ:ℂ)*backgroundBeta*source

theorem pressure_readout {g γ R lam μ : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)))
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b) {z m h α β : ℂ} {w : ℝ→Vec}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3))
    (M : CutoffResponse R lam D S φ z w m h α β) :
    let j:=limUnder atTop (terminalMomentum D S z w)
    ∃ ξ t L : ℝ→ℂ,
      let p:=boundaryTime D S z (fun r=>w r 0) ξ t;let k:=boundaryMixed D S z t L
      let c:=boundarySize lam (fun r=>w r 2) ξ L;let u:=gaugeMatterField φ ξ (fun r=>w r 3)
      Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (h/2)) ∧
      Tendsto (canonicalMomentum D S z lam (fun r=>w r 2) ξ t L) atTop (𝓝 (-(j+z*h)/2)) ∧
      Tendsto (canonicalPressure γ μ D S φ z lam p k c u) atTop (𝓝 (pressureLimit γ lam z (h/2) (-(j+z*h)/2) b.response α)) ∧
      StrongBF μ u α (β+(log μ:ℂ)*α) := by
  obtain ⟨ξ,t,L,X,G,I,Vs,S₀⟩:=M.fields
  let H:=fun r=>w r 0;let C:=fun r=>w r 2;let V:=fun r=>w r 3
  let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L;let c:=boundarySize lam C ξ L;let u:=gaugeMatterField φ ξ V
  let j:=limUnder atTop (terminalMomentum D S z w)
  have S1:Tendsto (canonicalAngular D S z H ξ t L) atTop (𝓝 (h/2)):=by
    apply (show Tendsto (fun r=> -cutoffStress D S z H ξ t L (-1) r) atTop (𝓝 (h/2)) by
      simpa only [neg_div,neg_neg] using (S₀ (-1)).neg).congr'
    filter_upwards with r using (canonical_sign ..).symm
  have J:=momentum_readout A F X G I (second_shift_readout A F Z W K.momentum M.metrics).2
  have source:=physical_scalar_Ward_source A F μp B (Vs μ μp)
  have corr:=((I.lapse.mul (canonical_anisotropy A F O)).div_const 2)
  refine ⟨ξ,t,L,S1,J,?_,Vs μ μp⟩
  apply (show Tendsto (fun r : ℝ=>(1+(lam:ℂ)/2)*canonicalAngular D S z H ξ t L r-z*canonicalMomentum D S z lam C ξ t L r+
    ((r:ℂ)*p r)*((r:ℂ)^2*cutoffAnisotropy D S r)/2+scalarWardSource γ μ D S φ u r)
    atTop (𝓝 (pressureLimit γ lam z (h/2) (-(j+z*h)/2) b.response α)) by
    simpa only [pressureLimit,zero_mul,zero_div,add_zero] using (((S1.const_mul (1+(lam:ℂ)/2)).sub (J.const_mul z)).add corr).add source).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  exact (finite_pressure_counterterm A e (P r e) (PP r e) K X G μ).symm

#print axioms pressure_readout
end AdS4CFT3.Scalar.Thermal.Polar.UV
