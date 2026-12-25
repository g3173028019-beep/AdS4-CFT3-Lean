import AdS4CFT3.ThermalHairPolarExceptionalWitness

/-!
# Exceptional-frequency implication on the original family

This is a conditional statement about poles of the actual physical
two-source pencil, not a proof that the pole condition ever occurs.
It exhibits one and the same witness throughout the open bulk exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Real Polar Polar.UV Polar.Hamilton Polar.Ingoing Polar.UV.Ensemble
open scoped Topology

theorem actual_ordered_exceptional_constraint (μ g γ : ℝ) (μp : 0<μ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    let A:=qBFAlpha R a
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (M : SourceMatrix) (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ),
      JointPlane g γ R lam D S φ τ z u v M h₀ h₁ j₀ j₁ b₀ b₁ ∧
      (z≠0 → (lam:ℂ)+2*z^2=0 → (physicalPencil M b₀ b₁).det=0 →
        ∃ c s : ℂ,let w:=superpose c s u v;let σ:=(c*h₀+s*h₁)/2;let α:=M.scalar c s
          let β:=c*b₀+s*b₁+(log μ:ℂ)*α
          (∀r,R<r → w r≠0) ∧ BoundaryData μ w 0 α β ∧ source (qCritical μ:ℂ) α β=0 ∧
          ((lam:ℂ)+2)*σ=2*(γ:ℂ)*(A:ℂ)*α) := by
  filter_upwards [actual_ordered_undivided_response μ g γ μp] with a H
  have bg:source (qCritical μ:ℂ) (qBFAlpha (qTR g γ a) a:ℂ) (qBFBeta (qTR g γ a) μ a ((qTY g γ a).1):ℂ)=0:=by
    apply sub_eq_zero.mpr;exact_mod_cast (fixed_family_robin_coefficients μp g γ a).symm
  dsimp only;intro lam z lp hz
  obtain ⟨u,v,M,h,k,j,l,b,d,N,row⟩:=H lam z lp hz
  exact ⟨u,v,M,h,k,j,l,b,d,N,fun nz q det=>N.exceptional_witness μp bg nz q row det⟩

#print axioms actual_ordered_exceptional_constraint
end AdS4CFT3.Scalar.Thermal

