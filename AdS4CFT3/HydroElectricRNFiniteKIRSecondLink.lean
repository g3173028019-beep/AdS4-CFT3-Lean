import AdS4CFT3.HydroElectricRNFiniteKActualIRLink
/-!
# The actual second radial derivatives obey the near-extreme RN limit operator

The first-order physical throat solution gives the actual ordinary
second derivative by differentiating J/F₂ away from R=0. Both
actual solution jets therefore have zero residual in the limit of
the near-extremal RN rescaled operator. This version does not
supply a second derivative value as a separate algebraic input.
-/
noncomputable section
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma F2_derivative (κ R:ℝ):HasDerivAt (F2 κ) (F2p κ R) R:=by
  unfold F2 F2p
  apply (((hasDerivAt_id' R).const_mul κ).fun_add
    ((hasDerivAt_id' R).fun_pow 2 |>.const_mul 6)).congr_deriv
  ring

lemma actual_second {κ R m:ℝ} {s:ℂ} {W J:ℝ→ℂ}
    (hκ:0≤κ) (hR:0<R)
    (A:∀r>0,HasDerivAt W (J r/(F2 κ r:ℂ)) r)
    (B:HasDerivAt J ((s^2/(F2 κ R:ℂ)+(m:ℂ))*W R) R):
    HasDerivAt (deriv W)
      (((s^2/(F2 κ R:ℂ)+(m:ℂ))*W R-(F2p κ R:ℂ)*deriv W R)/(F2 κ R:ℂ)) R:=by
  have n:(F2 κ R:ℂ)≠0:=ofReal_ne_zero.mpr (F2_pos hκ hR).ne'
  have E:deriv W=ᶠ[𝓝 R]fun r=>J r/(F2 κ r:ℂ):=by
    filter_upwards [Ioi_mem_nhds hR] with r H using (A r H).deriv
  apply ((B.fun_div (F2_derivative κ R).ofReal_comp n).congr_of_eventuallyEq E).congr_deriv
  rw [(A R hR).deriv]
  field_simp [n] <;>ring

theorem actual_throat_jet_residual {κ R m:ℝ} {s:ℂ} {W J:ℝ→ℂ}
    (hκ:0≤κ) (hR:0<R)
    (A:∀r>0,HasDerivAt W (J r/(F2 κ r:ℂ)) r)
    (B:HasDerivAt J ((s^2/(F2 κ R:ℂ)+(m:ℂ))*W R) R):
    scaledOp (F2 κ R) (F2p κ R) m s (W R) (deriv W R) (deriv (deriv W) R)=0:=by
  rw [(actual_second hκ hR A B).deriv]
  unfold scaledOp
  field_simp [ofReal_ne_zero.mpr (F2_pos hκ hR).ne'] <;>ring

open ThroatHypergeom

theorem actual_plus_rescaled_residual {κ K R:ℝ} (hκ:0<κ) (hK:0≤K) (hR:0<R) {s:ℂ} (S:0≤s.re):
    let W:=radialWave κ (dimP K) s
    Tendsto (fun ε=>scaledOp (throatMetric ε κ R) (throatPrime ε κ R) (throatVplus ε κ K R)
      s (W R) (deriv W R) (deriv (deriv W) R)) (𝓝 0) (𝓝 0):=by
  dsimp only
  have e:=actual_throat_jet_residual hκ.le hR
    (fun r H=>(physical_plus_IR hκ H hK S).1)
    (physical_plus_IR hκ hR hK S).2.1
  have L:=scaled_operator_limit_plus hκ.le hR K s
    (radialWave κ (dimP K) s R)
    (deriv (radialWave κ (dimP K) s) R)
    (deriv (deriv (radialWave κ (dimP K) s)) R)
  rwa [e] at L

theorem actual_minus_rescaled_residual {κ K R:ℝ} (hκ:0<κ) (hK:0≤K) (hR:0<R) {s:ℂ} (S:0≤s.re):
    let W:=radialWave κ (dimM K) s
    Tendsto (fun ε=>scaledOp (throatMetric ε κ R) (throatPrime ε κ R) (throatVminus ε κ K R)
      s (W R) (deriv W R) (deriv (deriv W) R)) (𝓝 0) (𝓝 0):=by
  dsimp only
  have e:=actual_throat_jet_residual hκ.le hR
    (fun r H=>(physical_minus_IR hκ H hK S).1)
    (physical_minus_IR hκ hR hK S).2.1
  have L:=scaled_operator_limit_minus hκ.le hR K s
    (radialWave κ (dimM K) s R)
    (deriv (radialWave κ (dimM K) s) R)
    (deriv (deriv (radialWave κ (dimM K) s)) R)
  rwa [e] at L

end AdS4CFT3.Planar.Hydro.FiniteKStability
