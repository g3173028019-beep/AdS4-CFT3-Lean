import AdS4CFT3.HydroElectricRNFiniteKThroatHypergeomWave
import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
/-!
# The two actual RN axial IR branches, at arbitrary real momentum

The convergent hypergeometric ingoing waves at the physical near-
extremal AdS₂ temperature are now instantiated at both actual RN
IR dimensions. Their canonical first-order equations match the
near-extremal scaled RN coefficients exactly at ε=0, for every
K≥0, κ>0, and Re s≥0. Their horizon-normalized regular
amplitudes are one. This is a complete IR ODE solution; matching
its UV ends to the full RN geometry is a distinct issue.
-/
noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open ThroatHypergeom

theorem physical_plus_IR {κ R K:ℝ} (hκ:0<κ) (hR:0<R) (hK:0≤K) {s:ℂ} (S:0≤s.re):
    HasDerivAt (radialWave κ (dimP K) s)
      (radialMomentum κ (dimP K) s R/(F2 κ R:ℂ)) R ∧
    HasDerivAt (radialMomentum κ (dimP K) s)
      ((s^2/(F2 κ R:ℂ)+(V 3 K (rootP 3 K) 1:ℂ))*radialWave κ (dimP K) s R) R ∧
    Tendsto (regularAmplitude κ (dimP K) s) (𝓝[>](0:ℝ)) (𝓝 1):=by
  obtain ⟨A,B⟩:=actual_generic_throat hκ hR (dimP K) S
  have E:6*localMass (dimP K)=V 3 K (rootP 3 K) 1:=by
    unfold localMass
    rw [(dimensions_real hK).2.2.1]
    unfold massP;ring
  have C:6*(localMass (dimP K):ℂ)=(V 3 K (rootP 3 K) 1:ℂ):=by exact_mod_cast E
  rw [C] at B
  exact ⟨A,B,regularAmplitude_tip hκ (dimP K) S⟩

theorem physical_minus_IR {κ R K:ℝ} (hκ:0<κ) (hR:0<R) (hK:0≤K) {s:ℂ} (S:0≤s.re):
    HasDerivAt (radialWave κ (dimM K) s)
      (radialMomentum κ (dimM K) s R/(F2 κ R:ℂ)) R ∧
    HasDerivAt (radialMomentum κ (dimM K) s)
      ((s^2/(F2 κ R:ℂ)+(V 3 K (rootM 3 K) 1:ℂ))*radialWave κ (dimM K) s R) R ∧
    Tendsto (regularAmplitude κ (dimM K) s) (𝓝[>](0:ℝ)) (𝓝 1):=by
  obtain ⟨A,B⟩:=actual_generic_throat hκ hR (dimM K) S
  have E:6*localMass (dimM K)=V 3 K (rootM 3 K) 1:=by
    unfold localMass
    rw [(dimensions_real hK).2.2.2]
    unfold massM;ring
  have C:6*(localMass (dimM K):ℂ)=(V 3 K (rootM 3 K) 1:ℂ):=by exact_mod_cast E
  rw [C] at B
  exact ⟨A,B,regularAmplitude_tip hκ (dimM K) S⟩

/-- At each fixed throat radius the actual IR field and its actual
derivatives solve the limit of the entire ε-rescaled RN differential
operator. This consistency statement involves no claim that the
normalized global UV solution has converged to the chosen throat
wave. -/
theorem plus_IR_operator_bridge {κ R K:ℝ} (hκ:0<κ) (hR:0<R) (hK:0≤K) {s:ℂ} (S:0≤s.re):
    let W:=radialWave κ (dimP K) s
    let J:=radialMomentum κ (dimP K) s
    Tendsto (fun ε=>scaledOp (throatMetric ε κ R) (throatPrime ε κ R)
      (throatVplus ε κ K R) s (W R) (J R/(F2 κ R:ℂ))
        (((s^2/(F2 κ R:ℂ)+(V 3 K (rootP 3 K) 1:ℂ))*W R-
          (F2p κ R:ℂ)*(J R/(F2 κ R:ℂ)))/(F2 κ R:ℂ))) (𝓝 0) (𝓝 0):=by
  dsimp only
  have A:=scaled_operator_limit_plus hκ.le hR K s
    (radialWave κ (dimP K) s R)
    (radialMomentum κ (dimP K) s R/(F2 κ R:ℂ))
    (((s^2/(F2 κ R:ℂ)+(V 3 K (rootP 3 K) 1:ℂ))*radialWave κ (dimP K) s R-
       (F2p κ R:ℂ)*(radialMomentum κ (dimP K) s R/(F2 κ R:ℂ)))/(F2 κ R:ℂ))
  have F0:(F2 κ R:ℂ)≠0:=ofReal_ne_zero.mpr (F2_pos hκ.le hR).ne'
  have h:scaledOp (F2 κ R) (F2p κ R) (V 3 K (rootP 3 K) 1) s
    (radialWave κ (dimP K) s R)
    (radialMomentum κ (dimP K) s R/(F2 κ R:ℂ))
    (((s^2/(F2 κ R:ℂ)+(V 3 K (rootP 3 K) 1:ℂ))*radialWave κ (dimP K) s R-
       (F2p κ R:ℂ)*(radialMomentum κ (dimP K) s R/(F2 κ R:ℂ)))/(F2 κ R:ℂ))=0:=by
    unfold scaledOp;field_simp [F0];ring
  rwa [h] at A

end AdS4CFT3.Planar.Hydro.FiniteKStability
