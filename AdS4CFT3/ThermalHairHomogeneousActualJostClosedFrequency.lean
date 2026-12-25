import AdS4CFT3.ThermalHairHomogeneousActualJostConnection
import AdS4CFT3.ThermalHairJostClosedSlab

/-!
# Actual homogeneous finite-radius limiting absorption, including zero frequency

The original Jost Volterra continuity theorem controls the actual
physical master field and its canonical momentum in the closed
Laplace half-plane. This particular family is not merely an
arbitrary pointwise analytic choice. The regular real-frequency
incoming field is the oblique limiting-absorption value.

At z=0 the master wave here is the zero-integration-constant
continuation of nonstatic constraints; it is not the entire
independent static homogeneous thermodynamic variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def closedLaplace : Set ℂ:={z:ℂ | 0≤z.re}

theorem actual_selected_homogeneous_master_closed_continuity
    {P:PhysicalWeylProblem} {k u₀:ℝ} {τ:ℝ→ℝ}
    (G:Jost.Background P.R k u₀ P.s (actualHomogeneousRadialLoad P) τ)
    (a:ℂ) {r:ℝ} (hr:P.R<r):
    let v:=fun z=>Jost.staticField z τ (Jost.selected G a z)
    ContinuousOn (fun z=>masterField (v z) r) closedLaplace∧
      ContinuousOn (fun z=>masterOpticalNormal (realLift P.s) (v z) (deriv (v z)) r) closedLaplace:=by
  let v:=fun z=>Jost.staticField z τ (Jost.selected G a z)
  have V:ContinuousOn (fun z=>v z r) closedLaplace:=Jost.static_selected_continuous_spectrum G a hr
  have M:ContinuousOn (fun z=>Jost.momentum (Jost.principal P.s) (v z) r) closedLaplace:=
    Jost.momentum_selected_continuous_spectrum G a hr
  constructor
  · exact continuousOn_const.mul V
  · have C:ContinuousOn (fun z=>(P.s r:ℂ)*v z r+
        Jost.momentum (Jost.principal P.s) (v z) r/(r:ℂ)) closedLaplace:=
      (continuousOn_const.mul V).add (M.div_const (r:ℂ))
    apply C.congr
    intro z hz
    unfold masterOpticalNormal scalarMomentum realLift Jost.momentum Jost.principal
    push_cast
    rfl

theorem actual_selected_homogeneous_master_interior_analytic
    {P:PhysicalWeylProblem} {k u₀:ℝ} {τ:ℝ→ℝ}
    (G:Jost.Background P.R k u₀ P.s (actualHomogeneousRadialLoad P) τ)
    (a:ℂ) {r:ℝ} (hr:P.R<r) {z:ℂ} (zp:0<z.re):
    let v:=fun z=>Jost.staticField z τ (Jost.selected G a z)
    AnalyticAt ℂ (fun z=>masterField (v z) r) z∧
      AnalyticAt ℂ (fun z=>masterOpticalNormal (realLift P.s) (v z) (deriv (v z)) r) z:=by
  let v:=fun z=>Jost.staticField z τ (Jost.selected G a z)
  have V:AnalyticAt ℂ (fun z=>v z r) z:=Jost.static_selected_analytic G a zp hr
  have M:AnalyticAt ℂ (fun z=>Jost.momentum (Jost.principal P.s) (v z) r) z:=
    Jost.momentum_selected_analytic G a zp hr
  constructor
  · exact analyticAt_const.mul V
  · have C:AnalyticAt ℂ (fun z=>(P.s r:ℂ)*v z r+
        Jost.momentum (Jost.principal P.s) (v z) r/(r:ℂ)) z:=
      (analyticAt_const.mul V).add M.div_const
    apply C.congr
    filter_upwards with w
    unfold masterOpticalNormal scalarMomentum realLift Jost.momentum Jost.principal
    push_cast
    rfl

theorem actual_homogeneous_normalized_ingoing_closed_family
    (P:PhysicalWeylProblem) (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃(ψ η b c:ℂ→ℝ→ℂ)(cH:ℂ→ℂ),
      (∀z∈closedLaplace,
        OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (ψ z) (η z)∧
        HomogeneousAdvancedTrace P.R P.s τ z (ψ z) (η z) (b z) (c z) P.R (cH z))∧
      (∀r>P.R,ContinuousOn (fun z=>ψ z r) closedLaplace∧ContinuousOn (fun z=>η z r) closedLaplace)∧
      (∀r>P.R,∀z:ℂ,0<z.re→AnalyticAt ℂ (fun v=>ψ v r) z∧AnalyticAt ℂ (fun v=>η v r) z):=by
  obtain ⟨u₀,G⟩:=actual_radial_load_Jost_background P T B clock
  let h:=Jost.selected G 1
  let v:=fun z=>Jost.staticField z τ (h z)
  let ψ:=fun z=>masterField (v z)
  let η:=fun z=>masterOpticalNormal (realLift P.s) (v z) (deriv (v z))
  let b:=fun (z:ℂ) (r:ℝ)=>(r:ℂ)*h z r
  let c:=fun (z:ℂ) (r:ℝ)=>h z r+(r:ℂ)*deriv (h z) r
  let cH:=fun z=>1+(P.R:ℂ)*Jost.indicial P.R k u₀ z 1
  refine ⟨ψ,η,b,c,cH,?_,?_,?_⟩
  · intro z hz
    simpa only [mul_one,ψ,η,b,c,cH,h,v] using
      actual_homogeneous_Jost_selected_physical P B T G 1 (show 0≤z.re from hz)
  · intro r hr
    exact actual_selected_homogeneous_master_closed_continuity G 1 hr
  · intro r hr z zp
    exact actual_selected_homogeneous_master_interior_analytic G 1 hr zp

#print axioms actual_selected_homogeneous_master_closed_continuity
#print axioms actual_homogeneous_normalized_ingoing_closed_family
end AdS4CFT3.Scalar.Thermal.Homogeneous
