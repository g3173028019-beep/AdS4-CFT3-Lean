import AdS4CFT3.ThermalHairHomogeneousStaticForcedDifferential
import AdS4CFT3.ThermalHairHomogeneousStaticTrueForcing

/-!
# Genuine independent static scalar solutions for real controls are real

The static Jacobi coefficients and true thermal forcing
are real when the independent charge is real. The
complex-conjugate field solves precisely the same
differential equation and retains the same regular
horizon data and finite derivative trace. Completeness
and uniqueness then imply the entire physical forced
scalar is real, not just its projective BF response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem static_scalar_conjugate_jet {v:ℝ→ℂ} {r:ℝ} (V:DifferentiableAt ℝ v r):
    HasDerivAt (fun x=>conj (v x)) (conj (deriv v r)) r:=by
  simpa only [Complex.star_def] using V.hasDerivAt.star

theorem actual_static_forced_differential_conjugate
    {P:PhysicalWeylProblem} {J:ℂ} {v:ℝ→ℂ}
    (H:ForcedStaticDifferential P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
      (actualStaticThermalLoad P J) (Jost.principal P.s) v):
    ForcedStaticDifferential P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
      (actualStaticThermalLoad P (conj J)) (Jost.principal P.s) (fun r=>conj (v r)):=by
  refine ⟨fun r hr=>(static_scalar_conjugate_jet (H.field r hr)).differentiableAt,?_⟩
  intro r hr
  have E:Jost.momentum (Jost.principal P.s) (fun r=>conj (v r))=ᶠ[𝓝 r]
      (fun r=>conj (Jost.momentum (Jost.principal P.s) v r)):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    unfold Jost.momentum
    rw [(static_scalar_conjugate_jet (H.field t ht)).deriv,map_mul,Complex.conj_ofReal]
  have D:=((H.momentum r hr).star)
  simp only [Complex.star_def,map_add,map_mul,Complex.conj_ofReal] at D
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold actualStaticThermalLoad
  simp only [map_mul,Complex.conj_ofReal,map_ofNat]

#print axioms actual_static_forced_differential_conjugate
end AdS4CFT3.Scalar.Thermal.Homogeneous
