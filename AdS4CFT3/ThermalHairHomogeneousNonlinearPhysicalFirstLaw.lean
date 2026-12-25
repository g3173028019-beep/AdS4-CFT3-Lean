import AdS4CFT3.ThermalHairHomogeneousStaticThermalCharge

/-! # Ordinary physical nonlinear mixed-energy first law

If the actual renormalized energy derivative is the proven physical
cutoff readout J/γ−β δα, add the genuine finite Robin energy term
κ α²/2 and the physical normalization γ Vol/(4πG). With the
actual moving horizon charge J=kRδR/2, this gives the ordinary
parameter derivative TδS+N(κ α−β)δα. The input derivative is the
actual finite-energy path derivative, not a definition by integrating
the desired thermodynamic first law.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Complex
open scoped Topology

def physicalNonlinearMixedEnergy (γ vol G κ:ℝ) (E:ℝ→ℂ) (α:ℝ→ℝ) (s:ℝ):ℝ:=
  (γ*staticThermalEnergyScale vol G)*(E s+((κ*α s^2/2:ℝ):ℂ)).re

def physicalAreaEntropy (vol G:ℝ) (R:ℝ→ℝ) (s:ℝ):ℝ:=vol*(R s)^2/(4*G)

theorem physical_area_entropy_path_jet {vol G t R0 δR:ℝ} {R:ℝ→ℝ}
    (r0:R t=R0) (J:HasDerivAt R δR t):
    HasDerivAt (physicalAreaEntropy vol G R) (staticHorizonEntropyDerivative vol G R0 δR) t:=by
  apply (((J.pow 2).const_mul vol).div_const (4*G)).congr_deriv
  unfold staticHorizonEntropyDerivative
  rw [r0]
  ring

theorem physical_nonlinear_mixed_energy_first_law
    {γ vol G κ t k R δR α0 β0 δα:ℝ} {E:ℝ→ℂ} {α:ℝ→ℝ} {J:ℂ}
    (gn:γ≠0) (GN:G≠0)
    (dE:HasDerivAt E (J/(γ:ℂ)-(β0:ℂ)*(δα:ℂ)) t)
    (A0:α t=α0) (dA:HasDerivAt α δα t)
    (moving:J=((k*R*δR/2:ℝ):ℂ)):
    HasDerivAt (physicalNonlinearMixedEnergy γ vol G κ E α)
      (staticHawkingTemperature k*staticHorizonEntropyDerivative vol G R δR+
        (γ*staticThermalEnergyScale vol G)*(κ*α0-β0)*δα) t:=by
  have dK:HasDerivAt (fun s=>κ*(α s)^2/2) (κ*α0*δα) t:=by
    apply (((dA.pow 2).const_mul κ).div_const 2).congr_deriv
    rw [A0]
    ring
  have D:=dE.fun_add dK.ofReal_comp
  have T:HasDerivAt (fun s=>(E s+((κ*(α s)^2/2:ℝ):ℂ)).re)
      (J/(γ:ℂ)-(β0:ℂ)*(δα:ℂ)+(κ*α0*δα:ℝ)).re t:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t D
  apply (T.const_mul (γ*staticThermalEnergyScale vol G)).congr_deriv
  have H:=actual_static_charge_thermal_first_law (vol:=vol) (G:=G) GN moving
  rw [moving,Complex.ofReal_re] at H
  rw [moving,←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_add,Complex.ofReal_re,←H]
  field_simp [gn]
  ring

#print axioms physical_nonlinear_mixed_energy_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
