import AdS4CFT3.ThermalHairHomogeneousDirichletEnergy

/-!
# Exact real BF Riccati comparison for a positive homogeneous growth parameter

For real z=n the real part of the genuine BF weighted system
obeys x'=r w/S, w'=(n²+Udef)x/(rS). In the large-growth range
n²+Udef>0 a positive advanced seed stays positive on the whole
exterior: the product xw is monotone, so neither factor can cross
zero. The susceptibility ratio y=x/w then has the exact derivative

    y' = r/S * (1-(n²+Udef)y²/r²).

For a lower bound Udef≥-C, the linear barrier
r/sqrt(n²-C) is a strict supersolution. If it dominates the
normalized incoming tip value, it dominates y everywhere.
The same argument gives an upper derivative comparison y'≤r/S.
This uses real parts, so it does not assert an unproved global
reality property of a chosen complex Jost representative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

structure RealBFPair (R n:ℝ) (s U x w:ℝ→ℝ):Prop where
  field : ∀r>R,HasDerivAt x (r/s r*w r) r
  normal : ∀r>R,HasDerivAt w ((n^2+U r)/(r*s r)*x r) r

theorem actual_homogeneous_real_parts_BF_pair (B:WeylBackground P)
    {n:ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η):
    RealBFPair P.R n P.s (actualHomogeneousDeformedPotential P)
      (fun r=>(homogeneousBFValue ψ r).re)
      (fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re):=by
  constructor
  · intro r hr
    have J:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (actual_homogeneous_BF_euler_rows B H hr).1
    apply J.congr_deriv
    have rp:=B.exterior.radius.trans hr
    have sn:P.s r≠0:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
    unfold homogeneousBFWeightedNormal
    simp [Complex.reCLM_apply,Complex.mul_re,Complex.div_re,Complex.div_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.normSq_apply,←Complex.ofReal_pow]
    field_simp [rp.ne',sn] <;> ring <;> simp
  · intro r hr
    have J:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (actual_homogeneous_weighted_normal_jet B H hr)
    apply J.congr_deriv
    have rp:=B.exterior.radius.trans hr
    have sn:P.s r≠0:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
    simp [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
    field_simp [rp.ne',sn] <;> ring <;> simp

theorem real_BF_pair_product_jet {R n:ℝ} {s U x w:ℝ→ℝ}
    (H:RealBFPair R n s U x w) {r:ℝ} (hr:R<r):
    HasDerivAt (fun t=>x t*w t)
      (r/s r*(w r)^2+(n^2+U r)/(r*s r)*(x r)^2) r:=by
  apply ((H.field r hr).fun_mul (H.normal r hr)).congr_deriv
  ring

#print axioms real_BF_pair_product_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
