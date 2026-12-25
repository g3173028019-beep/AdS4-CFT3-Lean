import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation
import AdS4CFT3.ThermalHairPolarDynamicRealHamiltonian

/-!
# Genuine real first derivative rows and continuity of their radial jets

Complex readout of the actual physical constraint
geometry is equivalent to ordinary differentiable
real profiles. The explicit real derivatives of D,S,
Z,p and b imply the continuous first radial metric
and scalar-gradient jets needed at each exterior
radius. This removes repeated smoothness inputs from
the horizon construction. No second background
radial derivatives are assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart
open scoped Topology

structure RealConstraintFirstJets (R γ:ℝ) (d s Z p b M:ℝ→ℝ):Prop where
  lapse : ∀r>R,HasDerivAt d (d r*γ*r*(p r)^2) r
  speed : ∀r>R,HasDerivAt s (Z r-γ*r*(p r)^2*s r) r
  redshift : ∀r>R,HasDerivAt Z (2*(d r+s r)/r^2-2*γ*(p r)^2*s r) r
  gradient : ∀r>R,HasDerivAt p (d r*b r/s r-2*p r/r-Z r*p r/s r+γ*r*(p r)^3) r
  force : ∀r>R,HasDerivAt b (M r*p r) r

theorem actual_real_constraint_first_jets
    {R γ:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ):
    RealConstraintFirstJets R γ d s Z p b M:=by
  constructor
  · intro r hr
    simpa [realLift,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.lapse r hr)
  · intro r hr
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)
  · intro r hr
    simpa [realLift,redshiftJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.redshift r hr)
  · intro r hr
    simpa [realLift,scalarGradientJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.gradient r hr)
  · intro r hr
    simpa [realLift,Function.comp_def,←Complex.ofReal_mul] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.force r hr)

namespace RealConstraintFirstJets
variable {R γ:ℝ} {d s Z p b M:ℝ→ℝ} (H:RealConstraintFirstJets R γ d s Z p b M)
include H

theorem lapse_deriv_cont {r:ℝ} (hr:R<r):ContinuousAt (deriv d) r:=by
  have D:ContinuousAt d r:=(H.lapse r hr).continuousAt
  have P:ContinuousAt p r:=(H.gradient r hr).continuousAt
  have C:ContinuousAt (fun x=>d x*γ*x*(p x)^2) r:=by fun_prop
  apply C.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (H.lapse x hx).deriv

theorem speed_deriv_cont {r:ℝ} (hr:R<r):ContinuousAt (deriv s) r:=by
  have S:ContinuousAt s r:=(H.speed r hr).continuousAt
  have Z0:ContinuousAt Z r:=(H.redshift r hr).continuousAt
  have P:ContinuousAt p r:=(H.gradient r hr).continuousAt
  have C:ContinuousAt (fun x=>Z x-γ*x*(p x)^2*s x) r:=by fun_prop
  apply C.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (H.speed x hx).deriv

theorem gradient_deriv_cont {r:ℝ} (hr:R<r) (rn:r≠0) (sn:s r≠0):
    ContinuousAt (deriv p) r:=by
  have D:ContinuousAt d r:=(H.lapse r hr).continuousAt
  have S:ContinuousAt s r:=(H.speed r hr).continuousAt
  have Z0:ContinuousAt Z r:=(H.redshift r hr).continuousAt
  have P:ContinuousAt p r:=(H.gradient r hr).continuousAt
  have B:ContinuousAt b r:=(H.force r hr).continuousAt
  have C:ContinuousAt (fun x=>d x*b x/s x-2*p x/x-Z x*p x/s x+γ*x*(p x)^3) r:=by
    fun_prop (disch:=first | exact rn | exact sn)
  apply C.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (H.gradient x hx).deriv

end RealConstraintFirstJets

#print axioms actual_real_constraint_first_jets
#print axioms RealConstraintFirstJets.gradient_deriv_cont
end AdS4CFT3.Scalar.Thermal.Homogeneous
