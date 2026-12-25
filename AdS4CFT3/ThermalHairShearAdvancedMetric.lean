import AdS4CFT3.ThermalHairShearHyperbolicOrbit
import AdS4CFT3.ThermalHairShearIngoing

/-!
# Ingoing regularity of the metric one-form, not just of its master

The Schwarzschild-coordinate B_r generally diverges at the horizon and
the oscillatory time phase has no limit there. Under v=t+τ the physical
orbit one-form is e^{zv}(b_v dv+b_r dr). The singular terms in b_r
cancel exactly: b_v=(S h′+zh)/r² and b_r=−h′/r². Thus the actual
mixed perturbation h_ai=r²B_a V_i has finite advanced components all
the way down to the nonextremal horizon, including real frequencies.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

def advancedV (z : ℂ) (τ : ℝ→ℝ) (Bt : ℝ→ℂ) (r : ℝ) :=
  Bt r/Jost.clockFactor z τ r
def advancedR (z : ℂ) (S τ : ℝ→ℝ) (Bt Br : ℝ→ℂ) (r : ℝ) :=
  (Br r-Bt r/(S r:ℂ))/Jost.clockFactor z τ r

theorem advanced_oneform (G : ArealData R k D0 D S τ) (z : ℂ) {h : ℝ→ℂ}
    {r : ℝ} (e : R<r) (d : DifferentiableAt ℝ h r) :
    let ψ:=Jost.staticField z τ h
    let Bt:=flux S ψ; let Br:=invariantRadial z S ψ
    advancedV z τ Bt r=((S r:ℂ)*deriv h r+z*h r)/(r:ℂ)^2 ∧
    advancedR z S τ Bt Br r= -deriv h r/(r:ℂ)^2 := by
  have f:=((Jost.clockFactor_jet (z:=z) G.optical e).fun_mul d.hasDerivAt).deriv
  have sn:=Complex.ofReal_ne_zero.mpr (G.optical.positive r e).ne'
  have rn:=Complex.ofReal_ne_zero.mpr (G.optical.radius.trans e).ne'
  have en:Jost.clockFactor z τ r≠0:=Complex.exp_ne_zero _
  dsimp only; unfold advancedV advancedR flux Jost.momentum Jost.staticField
  rw [f]
  unfold shearP invariantRadial timeWeight
  push_cast
  constructor <;> field_simp [sn,rn,en] <;> ring

theorem true_ingoing_metric_tip (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) {z : ℂ}
    (Z : 0≤z.re) :
    let ψ:=staticShear G q a z
    let Bt:=flux S ψ; let Br:=invariantRadial z S ψ
    Tendsto (advancedV z τ Bt) (𝓝[>]R) (𝓝 (z*a/(R:ℂ)^2)) ∧
    Tendsto (advancedR z S τ Bt Br) (𝓝[>]R) (𝓝 (-horizonJet R k D0 q a z/(R:ℂ)^2)) := by
  let h:=horizonField G q a z
  have H:=horizon_field_tip G q a Z
  have ser:Tendsto (fun t=>(S t:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp G.tip_zero
  have rr:Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)^2≠0:=pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G.optical.radius.ne')
  have d (r : ℝ) (e : R<r) : DifferentiableAt ℝ h r:=
    (rescale_jet ((Jost.selected_spec (G.conjugated q) (a/(R:ℂ)^2) Z).2.field r e)).differentiableAt
  constructor
  · have t:=((ser.mul H.2).add (H.1.const_mul z)).div (rr.pow 2) rn
    rw [zero_mul,zero_add] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r e using (advanced_oneform G z e (d r e)).1.symm
  · have t:=H.2.neg.div (rr.pow 2) rn
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r e using (advanced_oneform G z e (d r e)).2.symm

/-- Metric component along v at horizon, independently of the radial
coordinate singularity. For a unit mode the coefficient is exactly zV_i
after restoring r². -/
theorem true_horizon_source (G : ArealData R k D0 D S τ) (q : ℝ) {z : ℂ} (Z : 0≤z.re) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*advancedV z τ (flux S (staticShear G q 1 z)) r)
      (𝓝[>]R) (𝓝 z) := by
  have rr:Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h:=(rr.pow 2).mul (true_ingoing_metric_tip G q 1 Z).1
  have id:(R:ℂ)^2*(z*1/(R:ℂ)^2)=z:=by field_simp [Complex.ofReal_ne_zero.mpr G.optical.radius.ne']
  rwa [id] at h

#print axioms true_ingoing_metric_tip
end AdS4CFT3.Scalar.Thermal.Shear
