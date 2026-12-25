import AdS4CFT3.ThermalHairPolarInverseFlow
import AdS4CFT3.ThermalHairPolarConstraintRank

/-!
# An exterior four-data evolution equivalence on the actual ordered black hole

All frequencies, including zero and the imaginary axis, use one regular
radial system when λ>0. This result identifies the four-dimensional physical
hyperplane and proves equivalence of the full projected EKG rows in both
directions. It is not yet a horizon-to-boundary Green matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter
open scoped Topology

theorem slice_iff_evolution {g γ R lam c : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) (c0 : R<c) (z : ℂ) (H J C v : ℝ→ℂ) :
    let w:=stateOn S H J C v
    SliceEquations g γ R lam D S φ z H J C v ↔
    (∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) ∧
    einsteinCurrent g γ lam D S φ z w c=0 := by
  dsimp only
  constructor
  · intro M
    have G r (e : R<r):=actual_five_flow A M e (Z r e)
    constructor
    · intro r e
      exact (G r e).1.congr_deriv (actual_flow_matches (lam:=lam) A e (Z r e).ne' z _)
    · exact (actual_retained_constraint A c0 (Z c c0).ne' z _).mpr (G c c0).2
  · rintro ⟨W,h⟩
    exact reconstructed_slice A Z P PP W c0 h

end AdS4CFT3.Scalar.Thermal.Polar.Hamilton

namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton
open scoped Topology

theorem actual_ordered_longitudinal_evolution (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a)
    let φ:=qThermalHessianPhi g γ a
    ∀ (z : ℂ) (lam c : ℝ),0<lam → R<c →
    Module.finrank ℂ (LinearMap.ker (initialForm (coeffOn g γ lam D S φ z c)))=4 ∧
    (∀ H J C v : ℝ→ℂ,let w:=stateOn S H J C v
      SliceEquations g γ R lam D S φ z H J C v ↔
      (∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) ∧
      einsteinCurrent g γ lam D S φ z w c=0) ∧
    ∀ w : ℝ→Vec,(∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) →
      einsteinCurrent g γ lam D S φ z w c=0 →
      SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  filter_upwards [actual_ordered_positive_redshift g γ,actual_ordered_polar_background g γ,qThermal_path g γ] with a B A F
  dsimp only;intro z lam c lp ec
  have Z:=fun r (e : qTR g γ a<r)=>(B r e).2
  have P:=fun r (e : qTR g γ a<r)=>F.2.self_of_nhds.scalar r e
  have PP:=fun r (e : qTR g γ a<r)=>F.2.self_of_nhds.scalar₂ r e
  refine ⟨four_polar_initial_amplitudes (A.radius.trans ec) (A.lapse c ec) (A.speed c ec) (Z c ec) lp _ _ _ z,?_,?_⟩
  · exact fun H J C v=>slice_iff_evolution A Z P PP ec z H J C v
  · exact fun w W h=>reconstructed_slice A Z P PP W ec h

#print axioms actual_ordered_longitudinal_evolution
end AdS4CFT3.Scalar.Thermal
