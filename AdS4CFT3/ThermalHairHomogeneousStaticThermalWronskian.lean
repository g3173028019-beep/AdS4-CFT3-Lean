import AdS4CFT3.ThermalHairHomogeneousStaticForcedOptical
import AdS4CFT3.ThermalHairHomogeneousAdvancedBilinearWronskian

/-!
# Conserved sourced static thermal cross-Wronskian

For true regular static columns h (unit scalar, J=0)
and q (unit thermal charge, zero scalar seed), the
bilinear optical Wronskian W=ψ_h η_q−η_h ψ_q obeys
W'=2h(r p)'. The homogeneous column's normalized
lapse obeys ρ_h'=2γ r p h'. Therefore the genuinely
sourced conserved combination is
    W−2r p h+ρ_h/γ.
It provides the radial Maxwell reciprocity identity,
with absolutely no assumed finite-dimensional free
energy Hessian or interchange of UV limits.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem forced_optical_cross_Wronskian_jet
    {R:ℝ} {s U:ℝ→ℝ} {Q V ψ η φ χ:ℝ→ℂ}
    (F:ForcedRealOpticalRows R s U Q ψ η) (G:ForcedRealOpticalRows R s U V φ χ)
    {r:ℝ} (hr:R<r):
    HasDerivAt (homogeneousBilinearWronskian ψ η φ χ)
      ((ψ r*V r-Q r*φ r)/(r:ℂ)) r:=by
  apply (((F.field r hr).fun_mul (G.normal r hr)).fun_sub
    ((F.normal r hr).fun_mul (G.field r hr))).congr_deriv
  ring

def actualStaticThermalWronskian (P:PhysicalWeylProblem) (h q:ℝ→ℂ):ℝ→ℂ:=
  homogeneousBilinearWronskian (masterField h) (masterOpticalNormal (realLift P.s) h (deriv h))
    (masterField q) (masterOpticalNormal (realLift P.s) q (deriv q))

theorem actual_static_thermal_Wronskian_jet
    {P:PhysicalWeylProblem} (B:WeylBackground P) {h q:ℝ→ℂ}
    (H:ActualStaticForcedSolution P 1 0 h) (Q:ActualStaticForcedSolution P 0 1 q)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt (actualStaticThermalWronskian P h q)
      (2*h r*deriv (staticArealHairSlope (realLift P.p)) r) r:=by
  apply (forced_optical_cross_Wronskian_jet (actual_static_forced_optical_rows B H)
    (actual_static_forced_optical_rows B Q) hr).congr_deriv
  rw [←actual_static_thermal_source_readout B 0 hr,←actual_static_thermal_source_readout B 1 hr]
  unfold masterField
  field_simp [Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne']
  ring

def actualStaticThermalConserved (P:PhysicalWeylProblem) (h q ρ:ℝ→ℂ) (r:ℝ):ℂ:=
  actualStaticThermalWronskian P h q r-2*staticArealHairSlope (realLift P.p) r*h r+ρ r/(P.g:ℂ)

theorem actual_static_thermal_conserved_jet
    {P:PhysicalWeylProblem} (B:WeylBackground P) {h q ρ:ℝ→ℂ}
    (H:ActualStaticForcedSolution P 1 0 h) (Q:ActualStaticForcedSolution P 0 1 q)
    (L:∀r>P.R,HasDerivAt ρ (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv h r) r)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt (actualStaticThermalConserved P h q ρ) 0 r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have G:=actual_homogeneous_background B
  have D:DifferentiableAt ℝ (staticArealHairSlope (realLift P.p)) r:=
    I.differentiableAt.fun_mul (G.gradientDiff r hr)
  have E:=(((actual_static_thermal_Wronskian_jet B H Q hr).fun_sub
    ((D.hasDerivAt.fun_mul (H.field r hr).hasDerivAt).const_mul 2)).fun_add
    ((L r hr).div_const (P.g:ℂ)))
  convert E using 1
  · funext t
    unfold actualStaticThermalConserved
    ring
  · unfold staticArealHairSlope
    field_simp [Complex.ofReal_ne_zero.mpr B.gpos.ne'] <;> ring

theorem actual_static_thermal_conserved_exterior
    {P:PhysicalWeylProblem} (B:WeylBackground P) {h q ρ:ℝ→ℂ}
    (H:ActualStaticForcedSolution P 1 0 h) (Q:ActualStaticForcedSolution P 0 1 q)
    (L:∀r>P.R,HasDerivAt ρ (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv h r) r):
    ∃C:ℂ,∀r>P.R,actualStaticThermalConserved P h q ρ r=C:=
  isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(actual_static_thermal_conserved_jet B H Q L hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(actual_static_thermal_conserved_jet B H Q L hr).deriv)

#print axioms actual_static_thermal_conserved_exterior
end AdS4CFT3.Scalar.Thermal.Homogeneous
