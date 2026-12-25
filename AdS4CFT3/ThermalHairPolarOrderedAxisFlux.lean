import AdS4CFT3.ThermalHairPolarFluxArchivedFamily

/-!
# The original ordered-source pencil on the nonzero real-frequency axis

The same near-zero family of equilibria, not a fixed hypothetical
charged black hole, supplies all coefficients. The finite-hair statement
requires a positive scalar kinetic coefficient and a nonconstant compact
scalar harmonic. It asserts nothing about static or growing poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton Polar.UV Polar.Flux
open scoped Topology

theorem actual_ordered_nonzero_real_polar_pencils (g γ : ℝ) (gp : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝 0,
      let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
      let S:=qArealSpeed D F;let φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
      ∀ (lam : ℝ) (z : ℂ),0<lam → z.re=0 → z≠0 →
      ∃ (u v : ℝ→Vec) (P : SourceMatrix) (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ),
        JointPlane g γ R lam D S φ τ z u v P h₀ h₁ j₀ j₁ b₀ b₁ ∧
        P.det≠0 ∧ (∀κ : ℝ,(robinPencil P b₀ b₁ κ).det≠0) ∧ (physicalPencil P b₀ b₁).det≠0 := by
  filter_upwards [qThermal_path g γ,actual_ordered_polar_background g γ,actual_ordered_shear_geometry g γ,
    actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ,actual_ordered_polar_stress_wave_plane g γ]
    with a path A G F redshift readout
  dsimp only;intro lam z lp iz nz
  obtain ⟨u,v,P,h,k,j,l,b,t,J⟩:=readout lam z lp iz.ge
  have dpos:0<qOrderedHorizonLapse g γ a:=Real.exp_pos _
  have hz:=archived_joint_pencil A G dpos F.2 (fun r e=>(redshift r e).2)
    (fun r e=>path.2.self_of_nhds.scalar r e) (fun r e=>path.2.self_of_nhds.scalar₂ r e)
    (qWPV_value_limitH (a:=id) (qTY g γ) path.1.radius)
    (qWPV_deriv_limitH (a:=id) (qTY g γ) path.1.radius) lp gp iz nz J
  exact ⟨u,v,P,h,k,j,l,b,t,J,hz.1,hz.2,hz.2 (qCritical 1)⟩

#print axioms actual_ordered_nonzero_real_polar_pencils
end AdS4CFT3.Scalar.Thermal
