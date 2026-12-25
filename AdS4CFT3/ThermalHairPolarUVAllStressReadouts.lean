import AdS4CFT3.ThermalHairPolarUVTimeWard
import AdS4CFT3.ThermalHairPolarUVPressureReadout
import AdS4CFT3.ThermalHairPolarUVBackgroundEnthalpy
import AdS4CFT3.ThermalHairPolarUVSectionTraceProjections

/-!
# All four longitudinal mixed stress amplitudes at nonzero frequency

This theorem combines pressure, shape, spatial momentum, and energy
on one and the same source-preserving radial-gauge solution. The energy
is obtained from the finite-radius Einstein time constraint, with the
true background enthalpy and the BF contact retained. Its undivided
version also covers z=0; no static energy is inferred by division then.
The pressure/energy are in the explicit Dirichlet counterterm scheme.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def weightedEnergyLimit (γ lam : ℝ) (z m current enthalpy backgroundBeta source : ℂ) :=
  (lam:ℂ)*current-2*z*m*enthalpy-z*(2*(γ:ℂ)*backgroundBeta*source)

structure StressLimits (γ μ lam : ℝ) (D S φ : ℝ→ℝ) (z m τ J p₀ ZE α β : ℂ)
    (H C V ξ t L : ℝ→ℂ) : Prop where
  shear : Tendsto (canonicalAngular D S z H ξ t L) atTop (𝓝 τ)
  momentum : Tendsto (canonicalMomentum D S z lam C ξ t L) atTop (𝓝 J)
  pressure : Tendsto (canonicalPressure γ μ D S φ z lam (boundaryTime D S z H ξ t) (boundaryMixed D S z t L)
    (boundarySize lam C ξ L) (gaugeMatterField φ ξ V)) atTop (𝓝 p₀)
  energy : Tendsto (fun r=>z*canonicalEnergy γ μ D S φ lam (boundarySize lam C ξ L) (boundaryShape L) (gaugeMatterField φ ξ V) r)
    atTop (𝓝 ZE)
  scalar : StrongBF μ (gaugeMatterField φ ξ V) α β

theorem StressLimits.nonstatic_energy {γ μ lam : ℝ} {D S φ : ℝ→ℝ} {z m τ J p₀ ZE α β : ℂ} {H C V ξ t L : ℝ→ℂ}
    (S0 : StressLimits γ μ lam D S φ z m τ J p₀ ZE α β H C V ξ t L) (nz : z≠0) :
    Tendsto (canonicalEnergy γ μ D S φ lam (boundarySize lam C ξ L) (boundaryShape L) (gaugeMatterField φ ξ V)) atTop (𝓝 (ZE/z)) := by
  apply (S0.energy.div_const z).congr'
  filter_upwards with r;field_simp [nz]

theorem all_stress_limits {g γ R lam μ : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)))
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b) {z m h α β : ℂ} {w : ℝ→Vec}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3))
    (M : CutoffResponse R lam D S φ z w m h α β) :
    let j:=limUnder atTop (terminalMomentum D S z w);let τ:=h/2;let J:= -(j+z*h)/2
    ∃ ξ t L : ℝ→ℂ,StressLimits γ μ lam D S φ z m τ J (pressureLimit γ lam z τ J b.response α)
      (weightedEnergyLimit γ lam z m J (enthalpyValue D S) b.response α) α (β+(log μ:ℂ)*α)
      (fun r=>w r 0) (fun r=>w r 2) (fun r=>w r 3) ξ t L := by
  obtain ⟨ξ,t,L,X,G,I,U,Q⟩:=M.fields
  let H:=fun r=>w r 0;let C:=fun r=>w r 2;let V:=fun r=>w r 3
  let p:=boundaryTime D S z H ξ t;let c:=boundarySize lam C ξ L;let k:=boundaryMixed D S z t L
  let u:=gaugeMatterField φ ξ V
  let j:=limUnder atTop (terminalMomentum D S z w);let τ:=h/2;let J:= -(j+z*h)/2
  have S0:Tendsto (canonicalAngular D S z H ξ t L) atTop (𝓝 τ):=by
    apply (show Tendsto (fun r=> -cutoffStress D S z H ξ t L (-1) r) atTop (𝓝 (h/2)) by
      simpa only [neg_div,neg_neg] using (Q (-1)).neg).congr'
    filter_upwards with r using (canonical_sign ..).symm
  have J0:=momentum_readout A F X G I (second_shift_readout A F Z W K.momentum M.metrics).2
  have src:=physical_scalar_Ward_source A F μp B (U μ μp)
  have dif:=canonical_anisotropy A F O
  have ent:=(enthalpy_limit A F P PP).2
  have rz:=FirstJet.inverseRadius.value
  have ks:=radius_loss (k:=0) (radius_loss (k:=1) I.shift);simp only [pow_zero,one_mul] at ks
  have cl:Tendsto c atTop (𝓝 m):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(c r-m)*(r:ℂ)⁻¹+m) atTop (𝓝 m) by
      simpa only [mul_zero,zero_add] using (I.volume.mul rz).add_const m).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn;field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring
  refine ⟨ξ,t,L,S0,J0,?_,?_,U μ μp⟩
  · apply (show Tendsto (fun r : ℝ=>(1+(lam:ℂ)/2)*canonicalAngular D S z H ξ t L r-
      z*canonicalMomentum D S z lam C ξ t L r+((r:ℂ)*p r)*((r:ℂ)^2*cutoffAnisotropy D S r)/2+scalarWardSource γ μ D S φ u r)
      atTop (𝓝 (pressureLimit γ lam z τ J b.response α)) by
      simpa only [pressureLimit,zero_mul,zero_div,add_zero] using
        (((S0.const_mul (1+(lam:ℂ)/2)).sub (J0.const_mul z)).add ((I.lapse.mul dif).div_const 2)).add src).congr'
    filter_upwards [eventually_gt_atTop R] with r er using (finite_pressure_counterterm A er (P r er) (PP r er) K X G μ).symm
  · have mix:=(ks.const_mul (lam:ℂ)).add (cl.const_mul (2*z))
    have n:=(redshift_first F).1.value
    apply (show Tendsto (fun r : ℝ=>(lam:ℂ)*normRed D S r*canonicalMomentum D S z lam C ξ t L r-
      ((lam:ℂ)*k r+2*z*c r)*((r:ℂ)^3*cutoffAnisotropy D S r)-z*scalarWardSource γ μ D S φ u r)
      atTop (𝓝 (weightedEnergyLimit γ lam z m J (enthalpyValue D S) b.response α)) by
      simpa only [weightedEnergyLimit,cutoffAnisotropy,mul_one,mul_zero,zero_add] using
        ((((n.const_mul (lam:ℂ)).mul J0).sub (mix.mul ent)).sub (src.const_mul z))).congr'
    filter_upwards [eventually_gt_atTop R] with r er using (finite_energy_constraint A er K X G μ).symm

#print axioms all_stress_limits
#print axioms StressLimits.nonstatic_energy
end AdS4CFT3.Scalar.Thermal.Polar.UV
