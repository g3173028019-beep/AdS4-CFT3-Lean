import AdS4CFT3.DiskQESAngularStateModalEnergyFTC
import AdS4CFT3.DiskQESAngularActualIntegralFluxEndpoint
import AdS4CFT3.DiskQESAngularPositiveModeAxisEnergyFlux

/-!
# Actual positive L²-state mode axis energy flux vanishes
The actual energy-flux compact integral balance has an
integrable right side by true finite physical modal
energy and the measured L² source. Consequently its
axis limit exists. The actual product w p=t⁻⁴ times
finite positive angular and radial energies implies
v v′ is L¹. Since the physical radial weight is
linearly degenerate at the axis, a nonzero axis energy
flux would force nonintegrable |v v′|. Thus the state
mode's axis energy flux is zero without a classical C²
assumption or an imposed axis derivative boundary value.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_state_modal_energy_density_integrable {q : ℕ} {F v : ℝ→ℝ}
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (V0 : MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1))):
    IntegrableOn (stateModalEnergyDensity q F v) (Ioo (0:ℝ) 1) volume:=
  (R.add A).sub (F0.integrable_mul V0)

theorem actual_state_modal_height_product_integrable {q : ℕ} (Q : 0<q) {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>v t*deriv v t) (Ioo (0:ℝ) 1) volume := by
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv v) (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).2.continuousWithinAt
  have I:IntegrableOn (fun t=>(radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2)/(2*(q:ℝ)))
      (Ioo (0:ℝ) 1) volume:=(R.add A).div_const _
  apply I.mono' ((VC.mul DC).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change ‖v t*deriv v t‖≤_
  rw [Real.norm_eq_abs,mul_comm (v t)]
  exact (le_div_iff₀ (by positivity : 0<2*(q:ℝ))).mpr
    ((mul_comm _ _).trans_le (positive_mode_physical_product_bound Q (deriv v t) (v t) T))

theorem actual_state_positive_mode_axis_energy_flux_zero {q : ℕ} (Q : 0<q) {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) (V0 : MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1))):
    Tendsto (stateModalEnergyFlux v) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have I:=actual_state_modal_energy_density_integrable R A F0 V0
  have I0:IntervalIntegrable (stateModalEnergyDensity q F v) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr I
  have FI:IntegrableOn F (Ioo (0:ℝ) 1) volume:=F0.integrable (by norm_num)
  have FI0:∀r s,0 < r → r ≤ s → s < 1 → IntervalIntegrable F volume r s:=by
    intro r s R RS S
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le RS).mpr
    exact FI.mono_set (fun t T=>⟨R.trans T.1,T.2.trans_lt S⟩)
  obtain ⟨ℓ,L⟩:=actual_integral_flux_axis_limit I0
    (fun r s R RS S=>(actual_state_modal_compact_energy_balance V R RS S (FI0 r s R RS S)).symm)
  have I1:=actual_state_modal_height_product_integrable Q V R A
  have J0:IntervalIntegrable (fun t=>v t*deriv v t) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr I1
  have J1:IntervalIntegrable (fun t=>v (1-t)*deriv v (1-t)) volume 0 1:=by
    simpa only [sub_self,sub_zero] using (J0.comp_sub_left 1).symm
  have J:IntegrableOn (fun t=>v (1-t)*deriv v (1-t)) (Ioo (0:ℝ) (1/2)) volume:=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J1).mono_set
      (Ioo_subset_Ioo_right (by norm_num))
  have E:Tendsto (fun t=>radialWeight (1-t)*(v (1-t)*deriv v (1-t))) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=by
    apply (L.comp actual_reflect_axis_from_rim).congr
    intro t
    change v (1-t)*(radialWeight (1-t)*deriv v (1-t))=_
    ring
  have N:ℓ=0:=integrable_linearly_degenerate_flux_zero (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<8) J (fun t T=>physical_radial_weight_reflected_axis_upper T) E
  simpa only [N] using L

#print axioms actual_state_positive_mode_axis_energy_flux_zero
end AdS4CFT3.DiskQES.Angular
