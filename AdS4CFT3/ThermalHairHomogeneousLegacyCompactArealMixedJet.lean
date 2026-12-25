import AdS4CFT3.ThermalHairHomogeneousLegacyCompactArealWarp

/-! # The fixed-areal-radius mixed derivative really commutes on a moving compact family

Both orders of derivative follow from explicit ordinary
chain rules and local uniform compact first variation.
The two profile derivative terms and the moving coordinate's
mixed term are kept. This supplies the exact minimal
ordinary areal first-jet interface for the original real
nonlinear Einstein–KG Jacobi reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace LegacyCompactRadialFamilyFirstJet
variable {t:ℝ} {F G:ℝ→ℝ→ℝ} (C:LegacyCompactRadialFamilyFirstJet t F G)
include C

theorem actual_areal_mixed_jet
    {R:ℝ→ℝ} {δR r:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (hr:R t<r):
    DifferentiableAt ℝ (uniformFamilyVariation (legacyCompactArealPull R F) t) r∧
    HasDerivAt (fun s=>deriv (legacyCompactArealPull R F s) r)
      (deriv (uniformFamilyVariation (legacyCompactArealPull R F) t) r) t:=by
  let u:=physicalArealCompactCoordinate (R t) r
  let ur:=legacyCompactArealRadial (R t) r
  let c:=2*δR/R t
  have U:u∈Ioo (0:ℝ) 1:=physicalArealCompact_mem Rp hr
  have U0:HasDerivAt (physicalArealCompactCoordinate (R t)) ur r:=
    legacyCompactArealRadial_jet (Rp.trans hr).ne'
  have Us:HasDerivAt (fun s=>physicalArealCompactCoordinate (R s) r) (c*u) t:=
    physicalArealCompact_parameter_jet D Rp (Rp.trans hr)
  have Mix:=local_uniform_readout_mixed_derivatives U (C.valueProfile u U) (C.gradientProfile u U) C.radial
  have G0:= (C.radial2 u U).hasDerivAt
  have W:uniformFamilyVariation (legacyCompactArealPull R F) t=ᶠ[𝓝 r]
      (fun x=>deriv (fun s=>F s (physicalArealCompactCoordinate (R t) x)) t+
        (c*physicalArealCompactCoordinate (R t) x)*G t (physicalArealCompactCoordinate (R t) x)):=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (C.actual_moving_parameter_jet D Rp hx).deriv
  have J:=((Mix.comp r U0).fun_add ((U0.const_mul c).fun_mul (G0.comp r U0))).congr_of_eventuallyEq W
  have S:HasDerivAt (fun s=>G s (physicalArealCompactCoordinate (R s) r))
      (deriv (fun s=>G s u) t+(c*u)*deriv (G t) u) t:=by
    simpa only [smul_eq_mul] using (C.gradientProfile u U).moving_parameter rfl Us G0.differentiableAt
  have Rs:HasDerivAt (fun s=>legacyCompactArealRadial (R s) r) (c*ur) t:=
    legacyCompactArealRadial_parameter_jet D Rp (Rp.trans hr)
  have Y:=(S.fun_mul Rs).congr_of_eventuallyEq (C.actual_radial_gradient_path D.continuousAt Rp hr)
  refine ⟨J.differentiableAt,Y.congr_deriv ?_⟩
  rw [J.deriv]
  simp only [Function.comp_apply]
  ring

theorem actual_areal_ordinary_first_jet
    {R:ℝ→ℝ} {δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t):
    ArealFamilyOrdinaryFirstJet (R t) t (legacyCompactArealPull R F):=
  ⟨fun r hr=>(C.actual_moving_parameter_jet D Rp hr).differentiableAt,
    fun r hr=>C.actual_areal_fixed_radial Rp hr,
    fun r hr=>(C.actual_areal_mixed_jet D Rp hr).1,
    fun r hr=>(C.actual_areal_mixed_jet D Rp hr).2⟩

end LegacyCompactRadialFamilyFirstJet

#print axioms LegacyCompactRadialFamilyFirstJet.actual_areal_ordinary_first_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
