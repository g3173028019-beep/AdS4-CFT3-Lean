import AdS4CFT3.ThermalHairPolarDynamicHorizonStaticCenter
import AdS4CFT3.ThermalHairPolarUVExteriorJet

/-!
# Actual ordinary quartic EKG geometry supplies the original-name exterior ray

The real polynomial exterior chart is not an extra
frequency-dependent choice: restrict the true background
lapse, speed, redshift, scalar gradient, potential gradient
and Hessian to the ordinary radial half-line. Continuity
follows from the actual Einstein–KG jets and the scalar
field regularity. Positivity of the radius and nonzero
speed/redshift give its exact geometric denominator
conditions. No additional Cauchy-transfer hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window FiniteTransfer Frequency UVScale
open scoped Topology

def actualComplexRay {R a:ℝ} {f:ℝ→ℂ} (ra:R<a)
    (D:∀r>R,ContinuousAt f r):C(Ici a,ℂ):=
  ⟨fun x=>f x,continuousOn_iff_continuous_domRestrict.mp
    (fun r h=>(D r (ra.trans_le h)).continuousWithinAt)⟩

def physicalQuarticRealExterior {R a g γ:ℝ} {d s Z φ p:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (F:∀r>R,ContinuousAt φ r) (Zn:∀r>R,Z r≠0) (ra:R<a):
    RealExterior a d s Z φ p g where
  chart:={
    lapse:=actualComplexRay ra (fun r h=>(G.lapse r h).continuousAt)
    speed:=actualComplexRay ra (fun r h=>(G.speed r h).continuousAt)
    redshift:=actualComplexRay ra (fun r h=>(G.redshift r h).continuousAt)
    slope:=actualComplexRay ra (fun r h=>(G.gradient r h).continuousAt)
    potential:=actualComplexRay ra (fun r h=>(G.force r h).continuousAt)
    mass:=actualComplexRay ra (f:=realLift (fun r=>quarticHessian g (φ r))) (fun r hr=>by
      have fp:=F r hr
      change ContinuousAt (fun t:ℝ=>((-(9/4)+3*g*(φ t)^2:ℝ):ℂ)) r
      fun_prop (disch:=assumption))
    positive:=G.radius.trans ra
    speedNZ:=fun x=>G.nonzeroSpeed x (ra.trans_le x.property)
    redshiftNZ:=fun x=>Complex.ofReal_ne_zero.mpr (Zn x (ra.trans_le x.property))}
  realRows _:=⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem physicalQuarticRealExterior_inputs {R g γ:ℝ} {d s Z φ p:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (F:∀r>R,HasDerivAt φ (p r) r) (Zn:∀r>R,Z r≠0):
    ∀a>R,Nonempty (RealExterior a d s Z φ p g):=by
  intro a ra
  exact ⟨physicalQuarticRealExterior G (fun r hr=>(F r hr).continuousAt) Zn ra⟩

#print axioms physicalQuarticRealExterior
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
