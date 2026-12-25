import AdS4CFT3.ThermalHairPolarPhysicalCauchy

/-!
# Original-saddle initial-value theorem for the nonuniform coupled even field

On every sufficiently small ordered background every admissible four-datum
state, at any finite exterior reference radius, has one global open-exterior
realization. It is the actual coupled metric–matter solution and not a formal
fundamental matrix. No statement is made about uniformity at either
singular endpoint or absence of a boundary quasinormal pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton
open scoped Topology

theorem actual_ordered_longitudinal_cauchy (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a);
    let φ:=qThermalHessianPhi g γ a
    ∀ (z : ℂ) (lam c : ℝ),0<lam → R<c →
    Module.finrank ℂ (admissible g γ lam D S φ z c)=4 ∧
    (∀ r,R<r → ∃ T : admissible g γ lam D S φ z c ≃ₗ[ℂ] admissible g γ lam D S φ z r,
      ∀ W,(T W:Vec)=physicalEvolution g γ lam D S φ z c W r) ∧
    ∀ W : admissible g γ lam D S φ z c,
      let w:=physicalEvolution g γ lam D S φ z c W
      w c=W ∧ (∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) ∧
      SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) ∧
      ∀ v : ℝ→Vec,(∀ t,R<t → HasDerivAt v (dyn g γ lam D S φ z t (v t)) t) → v c=W → EqOn v w (Ioi R) := by
  filter_upwards [actual_ordered_positive_redshift g γ,actual_ordered_polar_background g γ,qThermal_path g γ] with a B A F
  dsimp only;intro z lam c lp ec
  have Z:=fun r (e : qTR g γ a<r)=>(B r e).2
  have P:=fun r (e : qTR g γ a<r)=>F.2.self_of_nhds.scalar r e
  have PP:=fun r (e : qTR g γ a<r)=>F.2.self_of_nhds.scalar₂ r e
  refine ⟨four_polar_initial_amplitudes (A.radius.trans ec) (A.lapse c ec) (A.speed c ec) (Z c ec) lp _ _ _ z,?_,?_⟩
  · exact fun r e=>⟨admissibleTransfer A Z P PP ec e,fun _=>rfl⟩
  · exact fun W=>physical_cauchy A Z P PP ec W.property

#print axioms actual_ordered_longitudinal_cauchy
end AdS4CFT3.Scalar.Thermal
