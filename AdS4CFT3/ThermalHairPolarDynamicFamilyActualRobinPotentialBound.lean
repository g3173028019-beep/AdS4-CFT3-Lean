import AdS4CFT3.ThermalHairPolarDynamicFamilyJointPotentialComparison
import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily
import AdS4CFT3.ThermalHairPolarDynamicRobinGlobalPotential

/-! # True family uniform Robin potential comparison at a fixed positive harmonic

These functions are the actual exact compactified physical
Robin potential entries and completed-square spectral weight
of the moving-radius family. Joint radial bounds and a
positive leading Gram floor give a single normalized lower
comparison on all nearby exteriors. The previous verified
physical conjugation Y=rW and spectral Gram identity then
translate this result back to the exact physical 2×2 potential,
with one C shared by every nearby background at this harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X]

def movingHarmonicData (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):Data:=
  let A:=P w.1
  physicalPath A.d A.s A.Z A.p A.b A.M A.g lam (movingPhysicalRadius P w)

def movingRobinGrav (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):ℝ:=
  normalizedGrav (movingHarmonicData P lam w)

def movingRobinMixed (P:X→PhysicalWeylProblem) (lam μ κ a:ℝ) (w:X×ℝ):ℝ:=
  robinNormalizedMixed (movingHarmonicData P lam w) (movingPhysicalRadius P w) (movingAngularTheta P μ κ a w)

def movingRobinScalar (P:X→PhysicalWeylProblem) (lam μ κ a:ℝ) (w:X×ℝ):ℝ:=
  robinNormalizedScalar (movingHarmonicData P lam w) (movingPhysicalRadius P w)
    (movingAngularTheta P μ κ a w) (movingAngularTau P μ κ a w)

def movingGramLeading (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):ℝ:=
  gramLeading (movingHarmonicData P lam w)

def movingGramMix (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):ℝ:=
  gramMix (movingHarmonicData P lam w) (movingPhysicalRadius P w)

structure MovingRobinJointBounds (b:X) (P:X→PhysicalWeylProblem) (lam μ κ a:ℝ):Prop where
  grav : JointRadialBound b (movingRobinGrav P lam)
  mixed : JointRadialBound b (movingRobinMixed P lam μ κ a)
  scalar : JointRadialBound b (movingRobinScalar P lam μ κ a)
  leading : JointRadialPositiveFloor b (movingGramLeading P lam)
  mix : JointRadialBound b (movingGramMix P lam)

theorem moving_actual_robin_uniform_potential_lower
    {b:X} {P:X→PhysicalWeylProblem} {lam μ κ a g:ℝ}
    (gp:0<g) (J:MovingRobinJointBounds b P lam μ κ a)
    (B:∀x,WeylBackground ((P x).withHarmonic lam))
    (ge:∀ᶠ x in 𝓝 b,(P x).g=g):
    ∃C:ℝ,0≤C∧∀ᶠ x in 𝓝 b,∀r>(P x).R,∀Y Z:ℂ,
      let A:=P x
      let q:=physicalPath A.d A.s A.Z A.p A.b A.M A.g lam r
      -C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) Y Z≤
        quadratic (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v11
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v12
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v22 Y Z:=by
  obtain ⟨C,Cp,near⟩:=family_global_weighted_potential_lower
    (G:=2*g) (by positivity) J.grav J.mixed J.scalar J.leading J.mix
  refine ⟨C,Cp,?_⟩
  filter_upwards [near,ge] with x h gx
  intro r hr Y Z
  let A:=P x
  let t:=r-A.R
  let q:=physicalPath A.d A.s A.Z A.p A.b A.M A.g lam r
  let H:=B x
  have tp:0<t:=sub_pos.mpr hr
  have re:movingPhysicalRadius P (x,t)=r:=by unfold movingPhysicalRadius;dsimp [t,A];ring
  have qe:movingHarmonicData P lam (x,t)=q:=by unfold movingHarmonicData;rw [re];rfl
  have G0:q.gamma=g:=gx
  have rp:0<r:=H.exterior.radius.trans hr
  have fp:0<q.F:=H.exterior.speed r hr
  have ln:q.L≠0:=(H.exterior.chart r hr).ell
  have r0:q.rho=(r⁻¹)^2:=rfl
  apply robin_comparison_from_normalized q r (robinTheta μ κ a r) (robinTau μ κ a r) C rp fp ln r0
  intro y z
  have T:=h t tp y z
  unfold movingRobinGrav movingRobinMixed movingRobinScalar movingGramLeading movingGramMix movingAngularTheta movingAngularTau at T
  rw [qe,re,←G0] at T
  exact T

#print axioms moving_actual_robin_uniform_potential_lower
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
