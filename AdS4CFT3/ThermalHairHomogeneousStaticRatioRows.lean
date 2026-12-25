import AdS4CFT3.ThermalHairHomogeneousStaticCrossWronskian

/-! # Actual static-ground-state transformation of the nonstatic master

For a strictly positive selected static optical master ψ₀, the
ratio x=Re ψ_n/Re ψ₀ and actual cross Wronskian W obey the
cooperative first-order equations

    x'=W/(S ψ₀²),      W'=n² ψ₀² x/S.

Their product derivative is positive. Starting with the true
ingoing tip normalization, positivity survives globally without
dividing by the growing master or assuming a positive original
Schrödinger potential. This is the physical one-dimensional
ground-state comparison relevant to a nodeless finite-hair branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_ratio_cross_Wronskian_rows
    {R n:ℝ} {s U:ℝ→ℝ} {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀)
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (sp:∀r>R,0<s r) (pos:∀r>R,0<(ψ₀ r).re):
    let x:=fun r=>(ψ r).re/(ψ₀ r).re
    let w:=realStaticCrossWronskian ψ₀ η₀ ψ η
    (∀r>R,HasDerivAt x ((1/(s r*(ψ₀ r).re^2))*w r) r)∧
    (∀r>R,HasDerivAt w ((n^2*(ψ₀ r).re^2/s r)*x r) r):=by
  let x:=fun r=>(ψ r).re/(ψ₀ r).re
  let w:=realStaticCrossWronskian ψ₀ η₀ ψ η
  constructor
  · intro r hr
    have H0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (S.field r hr)
    have H1:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (H.field r hr)
    apply (H1.div H0 (pos r hr).ne').congr_deriv
    simp [w,realStaticCrossWronskian,Complex.div_re,Complex.mul_re,Complex.normSq_apply,
      Complex.ofReal_re,Complex.ofReal_im,Complex.reCLM_apply]
    field_simp [(sp r hr).ne',(pos r hr).ne'] <;> ring
  · intro r hr
    apply (real_static_cross_Wronskian_jet S H hr (sp r hr).ne').congr_deriv
    dsimp [x]
    field_simp [(sp r hr).ne',(pos r hr).ne'] <;> ring


#print axioms actual_static_ratio_cross_Wronskian_rows
end AdS4CFT3.Scalar.Thermal.Homogeneous
