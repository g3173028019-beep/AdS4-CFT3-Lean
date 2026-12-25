import AdS4CFT3.ThermalHairHomogeneousOpticalClockPrimitive
import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryRealJets
import AdS4CFT3.ThermalHairHomogeneousActualOpticalBoundaryClock

/-! # Construct the actual boundary-normalized optical clock

The actual nonlinear constraint geometry supplies the differentiability
of the positive exterior speed. Its reciprocal has the exterior
primitive constructed by the fundamental theorem of calculus. Its
finite UV limit is removed, so the advanced boundary time and original
boundary time match, and its true horizon limit is minus infinity.
The physical canonical Jost family therefore needs no additional
independent optical time or origin.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_optical_clock_exists {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    ∃τ:ℝ→ℝ,(∀r>P.R,HasDerivAt τ (1/P.s r) r)∧
      Tendsto τ atTop (𝓝 0)∧Tendsto τ (𝓝[>]P.R) atBot:=by
  let f:=opticalClockPrimitive P.R P.s
  have J:=actual_real_constraint_first_jets B.geom
  have D:∀r>P.R,HasDerivAt f (1/P.s r) r:=fun _ hr=>
    opticalClockPrimitive_derivative (fun _ hx=>(J.speed _ hx).continuousAt) T.speed hr
  obtain ⟨A,ak⟩:=actual_homogeneous_concrete_Jost_data B T D
  obtain ⟨q,L,_⟩:=A.actual_optical_clock_finite_boundary B
  let τ:=fun r=>f r-q
  have Dt:∀r>P.R,HasDerivAt τ (1/P.s r) r:=fun r hr=>(D r hr).sub_const q
  have L0:Tendsto τ atTop (𝓝 0):=by simpa only [sub_self] using L.sub_const q
  have LH:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio Dt
  exact ⟨τ,Dt,L0,LH⟩

theorem actual_boundary_normalized_Jost_data {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    ∃(τ:ℝ→ℝ) (A:ActualHomogeneousJostData P τ),
      A.k=k∧Tendsto τ atTop (𝓝 0)∧Tendsto τ (𝓝[>]P.R) atBot:=by
  obtain ⟨τ,D,L0,LH⟩:=actual_optical_clock_exists B T
  obtain ⟨A,ak⟩:=actual_homogeneous_concrete_Jost_data B T D
  exact ⟨τ,A,ak,L0,LH⟩

#print axioms actual_optical_clock_exists
#print axioms actual_boundary_normalized_Jost_data
end AdS4CFT3.Scalar.Thermal.Homogeneous
