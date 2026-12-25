import AdS4CFT3.ThermalHairHomogeneousLegacyJointStationaryCauchy
import AdS4CFT3.ThermalHairHomogeneousLegacyJointMovingSourceDeterminants

/-! # Joint BF source determinants from the actual six incoming seed fields

The actual advanced normalized columns determine the
ordinary physical Cauchy columns including exp(zτ)
using the true UV-zero optical primitive. Choose
one fixed absolute radius 3 beyond the reference
horizon R=1 and the supplied moving matching distance
0<e≤1/2. No joint continuity of additional phase,
matching data or selected global wave is assumed.
The actual original real background and already
constructed joint advanced seed determine both source
determinants via exact physical ordinary propagation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.Window Polar.FiniteTransfer Polar.Frequency
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

set_option maxHeartbeats 400000 in
theorem actual_original_joint_normalized_seed_sources
    {R δ:ℝ→ℝ} {b γ lam μ h a e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (pos:∀u,∀r>R u,0<legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u) r)
    (cont:∀u,∀r>R u,ContinuousAt (legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u)) r)
    (τ:ℝ→ℝ→ℝ)
    (τd:∀ᶠ u in 𝓝 b,∀r>R u,HasDerivAt (τ u) (1/legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u) r) r)
    (τUV:∀ᶠ u in 𝓝 b,Tendsto (τ u) atTop (𝓝 0))
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b) (z:X→ℂ) (Z:ContinuousAt z x0)
    (U V:∀x,Seed (R (s x)) (R (s x)+a))
    (UC:ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (U x)) x0)
    (VC:ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (V x)) x0)
    (ep:0<e) (ea:e<a) (es:e≤1/2)
    (H:∀u,OriginalMovingRealExterior R γ lam μ h e m χ φ u)
    (K:∀u,OriginalQuarticRealExterior R γ lam μ h 3 m χ φ u)
    (κ:ℝ) (mp:0<μ):
    let u:=originalMovingStationaryInput R m χ τ s z U ep ea
    let v:=originalMovingStationaryInput R m χ τ s z V ep ea
    let Su:=originalMovingSourceColumn H s z u
    let Sv:=originalMovingSourceColumn H s z v
    ContinuousAt (Su.dirichletDeterminant Sv) x0 ∧
    ContinuousAt (Su.robinDeterminant Sv (fun _=>κ) (fun _=>μ)) x0:=by
  let u:=originalMovingStationaryInput R m χ τ s z U ep ea
  let v:=originalMovingStationaryInput R m χ τ s z V ep ea
  have Cu:ContinuousAt u x0:=actual_original_moving_stationary_input_continuity gp hp Rc Rb D E pos cont τ τd τUV s sc sb z Z U UC ep ea
  have Cv:ContinuousAt v x0:=actual_original_moving_stationary_input_continuity gp hp Rc Rb D E pos cont τ τd τUV s sc sb z Z V VC ep ea
  exact actual_original_joint_moving_source_determinants (c:=4) gp hp ep (by linarith) Rc Rb D E H K s sc sb z Z u v Cu Cv (by linarith) (by norm_num) κ mp

#print axioms actual_original_joint_normalized_seed_sources
end AdS4CFT3.Scalar.Thermal.Homogeneous
