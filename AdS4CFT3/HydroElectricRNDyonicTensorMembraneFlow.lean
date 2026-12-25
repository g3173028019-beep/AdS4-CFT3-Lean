import AdS4CFT3.HydroElectricRNDyonicTensorCutoffImpedance
import AdS4CFT3.HydroElectricRNDyonicTensorIntrinsicStress
/-!
# Exact nonsingular radial membrane flow at finite frequency

The true bare impedance W=−Π/(zH) evolves by
W′=z(W²−r⁴)/(r²U) on the entire exterior. The boundary condition is
W→h² at the physical future horizon. This is a global Riccati chart for
every nonzero closed causal frequency only because radial-node exclusion
was actually proved. The intrinsic UV stress is recovered by subtracting
its cutoff curvature term; the unrenormalized W itself has a linear
divergence and is not the boundary viscosity at ω≠0.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy

theorem riccati_flow {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ}
    (causal:z.re≤0) (nz:z≠0) (hr:h<r):
    HasDerivAt (fun u=>running hp hot u z)
      (z*((running hp hot r z)^2-(r:ℂ)^4)/((r:ℂ)^2*(black h n b r:ℂ))) r:=by
  let H:=incoming hp hot z
  obtain ⟨_,_,S,_⟩:=incoming_spec hp hot causal
  have d:=flux_deriv hp hr S
  have hn:H r≠0:=field_ne hp hot causal hr
  have zn:=mul_ne_zero nz hn
  have u:=((d.neg).fun_div ((S r hr).1.hasDerivAt.const_mul z) zn)
  apply u.congr_deriv
  unfold running flux
  have rn:=Complex.ofReal_ne_zero.mpr (hp.trans hr).ne'
  have un:=Complex.ofReal_ne_zero.mpr (lapse_positive hp hot hr).ne'
  change _=z*((-((r:ℂ)^2*((black h n b r:ℂ)*deriv H r-z*H r))/(z*H r))^2-(r:ℂ)^4)/((r:ℂ)^2*(black h n b r:ℂ))
  dsimp only [H,Pi.neg_apply,Pi.mul_apply,Pi.div_apply] at hn ⊢
  field_simp [nz,hn,rn,un] <;>ring

theorem membrane_initial {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ}
    (causal:z.re≤0) (nz:z≠0):
    Tendsto (fun r=>running hp hot r z) (𝓝[>]h) (𝓝 ((h:ℂ)^2)):=by
  obtain ⟨E,I,_,_⟩:=incoming_spec hp hot causal
  have Y:Tendsto (incoming hp hot z) (𝓝[>]h) (𝓝 1):=
    E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have J:=horizon_flux (n:=n) (b:=b) hp z I
  rw [E.horizon,mul_one] at J
  have go:=J.neg.div (Y.const_mul z) (by rwa [mul_one] : z*1≠0)
  have v: -(-(h:ℂ)^2*z)/(z*1)=(h:ℂ)^2:=by field_simp [nz]
  rw [v] at go
  exact go.congr' (Eventually.of_forall (fun r=>rfl))

theorem canonical_readout {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ}
    (causal:z.re≤0) (nz:z≠0) (hr:h<r):
    intrinsic h n b z (incoming hp hot z) r/incoming hp hot z r=
      -z*(running hp hot r z+z*r):=by
  have f:=field_ne hp hot causal hr
  unfold intrinsic running;field_simp [nz,f] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
