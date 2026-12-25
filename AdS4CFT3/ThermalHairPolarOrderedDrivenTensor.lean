import AdS4CFT3.ThermalHairPolarDrivenRobinTensor

/-!
# Scale-covariant full stress response on the original ordered saddle

Inverting the realized mixed pencil is the only added pointwise
hypothesis. This neither assumes the Dirichlet determinant is nonzero
nor asserts absence of longitudinal bound states. Sources and the two
horizon amplitudes are explicitly related on the common physical pair.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Real Polar Polar.UV Polar.Ingoing Polar.Hamilton Polar.UV.Ensemble
open scoped Topology

theorem actual_ordered_driven_Robin_tensor (μ g γ : ℝ) (μp : 0<μ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    let A:=qBFAlpha R a;let B:=qBFBeta R μ a ((qTY g γ a).1)
    source (qCritical μ:ℂ) A B=0 ∧
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (M : SourceMatrix) (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ),
      JointPlane g γ R lam D S φ τ z u v M h₀ h₁ j₀ j₁ b₀ b₁ ∧
      let Q:=physicalPencil M b₀ b₁
      (Q.det≠0 → ∀ m j : ℂ,let c:=Q.sizeAt m j;let s:=Q.matterAt m j;let w:=superpose c s u v
        let h:=c*h₀+s*h₁;let σ:=h/2;let J:= -(c*j₀+s*j₁+z*h)/2
        let α:=M.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
        ∃ ξ t L : ℝ→ℂ,RobinResponse γ μ lam D S φ (qCritical μ:ℂ) z A B m j σ J (enthalpyValue D S) α β w ξ t L) := by
  filter_upwards [actual_ordered_polar_stress_wave_plane g γ,actual_ordered_polar_background g γ,
    actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ,qThermal_path g γ] with a T A F Z path
  let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let N:=qThermalHessianF g γ a;let S:=qArealSpeed D N
  have O:Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)):=by
    apply F.1.congr'
    filter_upwards [eventually_gt_atTop R] with r er
    have nz:D r≠0:=(A.lapse r er).ne'
    change N r-r^2=D r*N r/D r-r^2
    field_simp [nz]
  have B:=qRaw_pull_BF path.1.radius μp a ((qTY g γ a).1)
  dsimp only;constructor
  · apply sub_eq_zero.mpr;exact_mod_cast (fixed_family_robin_coefficients μp g γ a).symm
  · intro lam z lp hz
    obtain ⟨u,v,M,h₀,h₁,j₀,j₁,b₀,b₁,N⟩:=T lam z lp hz
    refine ⟨u,v,M,h₀,h₁,j₀,j₁,b₀,b₁,N,?_⟩
    exact fun n m j=>N.driven_full_tensor A F.2 (fun r e=>(Z r e).2) O
      (fun r e=>path.2.self_of_nhds.scalar r e) (fun r e=>path.2.self_of_nhds.scalar₂ r e) μp B n m j

#print axioms actual_ordered_driven_Robin_tensor
end AdS4CFT3.Scalar.Thermal

