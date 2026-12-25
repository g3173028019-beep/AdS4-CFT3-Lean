import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalSourceRestart

/-! # True original joint moving-source determinant continuity

Starting at a fixed positive moving distance from the
actual family horizon, its true stationary Cauchy
normalizations propagate through the ordinary real
exterior. A common absolute radius can be chosen
strictly within the genuine moving annulus, where
the actual Cauchy data vary continuously. Exact
physical restart identifies its three UV observables
with the moving-ray observables. Both true source
determinants are thus continuous in the original
background and frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.Window Polar.FiniteTransfer
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

set_option maxHeartbeats 400000 in
theorem actual_original_joint_moving_source_determinants
    {R δ:ℝ→ℝ} {b γ lam μ h a c e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (ap:0<a) (ac:a≤c) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (K:∀u,OriginalQuarticRealExterior R γ lam μ h e m χ φ u)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0)
    (u v:X→Cell) (U:ContinuousAt u x0) (V:ContinuousAt v x0)
    (e0:1+a<e) (e1:e<1+c) (κ:ℝ) (mp:0<μ):
    let Su:=originalMovingSourceColumn H s z u
    let Sv:=originalMovingSourceColumn H s z v
    ContinuousAt (Su.dirichletDeterminant Sv) x0 ∧
    ContinuousAt (Su.robinDeterminant Sv (fun _=>κ) (fun _=>μ)) x0:=by
  let u0:=originalAbsoluteCauchy H s z u e
  let v0:=originalAbsoluteCauchy H s z v e
  have C1:ContinuousAt u0 x0:=actual_original_moving_to_absolute_cauchy_continuity gp ap ac Rc Rb D E H s sc sb z Z u U e0 e1
  have C2:ContinuousAt v0 x0:=actual_original_moving_to_absolute_cauchy_continuity gp ap ac Rc Rb D E H s sc sb z Z v V e0 e1
  have epos:1<e:=by linarith
  have F:=actual_original_joint_source_parameter_determinants gp hp epos Rc Rb D E K s sc sb z Z u0 v0 C1 C2 κ mp
  have R0:ContinuousAt R (s x0):=by rw [sb];exact Rc
  have T:ContinuousAt (fun x=>R (s x)+a) x0:=(R0.comp sc).add continuousAt_const
  have T0:R (s x0)+a<e:=by rw [sb,Rb];exact e0
  have B:∀ᶠ x in 𝓝 x0,R (s x)+a≤e:=(T.tendsto.eventually (Iio_mem_nhds T0)).mono fun _ h=>h.le
  have eq:=original_physical_source_restart_determinants H K s z u v B κ
  exact ⟨F.1.congr eq.1,F.2.congr eq.2⟩

#print axioms actual_original_joint_moving_source_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
