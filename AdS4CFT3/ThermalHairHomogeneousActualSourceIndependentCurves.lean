import AdS4CFT3.ThermalHairHomogeneousStaticSourceLocalChart

/-! # Identify a genuine chart derivative from two independent physical curves

The actual nonlinear branches may use amplitude and
fixed-ensemble parameters, not the coordinate axes of a
horizon chart. Two ordinary differentiable curves suffice
to identify the whole Fréchet derivative whenever their
actual tangent directions are independent. This gives
the derivative transport needed for the physical nonlinear
source and state maps, without assuming existence of
any particular global family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_plane_linearMap_eq_from_independent_directions
    {L K:(ℝ×ℝ)→L[ℝ] E} {u v:ℝ×ℝ}
    (ind:u.1*v.2-u.2*v.1≠0) (U:L u=K u) (V:L v=K v):
    L=K:=by
  let T:=realThermalJacobianEquiv u.1 v.1 u.2 v.2 (by simpa only [mul_comm v.1 u.2] using ind)
  apply ContinuousLinearMap.ext
  intro x
  let c:=T.symm x
  have X:T c=x:=T.apply_symm_apply x
  have decomp:T c=c.1 • u+c.2 • v:=by
    apply Prod.ext <;> simp [T,realThermalJacobianEquiv,smul_eq_mul] <;> ring
  rw [←X,decomp,map_add,map_add,map_smul,map_smul,map_smul,map_smul,U,V]

theorem genuine_chart_direction_from_curve
    {F:(ℝ×ℝ)→E} {x v:ℝ×ℝ} {L:(ℝ×ℝ)→L[ℝ] E}
    (D:HasFDerivAt F L x)
    {t:ℝ} {h:ℝ→ℝ×ℝ} {f:ℝ→E} {w:E}
    (h0:h t=x) (H:HasDerivAt h v t) (G:HasDerivAt f w t)
    (E:∀ᶠ s in 𝓝 t,f s=F (h s)):
    L v=w:=by
  have D0:HasFDerivAt F L (h t):=by rwa [h0]
  exact ((D0.comp_hasDerivAt t H).congr_of_eventuallyEq E).unique G

theorem genuine_chart_derivative_from_independent_curves
    {F:(ℝ×ℝ)→E} {x u v:ℝ×ℝ} {L:(ℝ×ℝ)→L[ℝ] E}
    (D:DifferentiableAt ℝ F x) (ind:u.1*v.2-u.2*v.1≠0)
    {t₁ t₂:ℝ} {h₁ h₂:ℝ→ℝ×ℝ} {f₁ f₂:ℝ→E}
    (h₁0:h₁ t₁=x) (h₂0:h₂ t₂=x)
    (H₁:HasDerivAt h₁ u t₁) (H₂:HasDerivAt h₂ v t₂)
    (G₁:HasDerivAt f₁ (L u) t₁) (G₂:HasDerivAt f₂ (L v) t₂)
    (E₁:∀ᶠ s in 𝓝 t₁,f₁ s=F (h₁ s))
    (E₂:∀ᶠ s in 𝓝 t₂,f₂ s=F (h₂ s)):
    HasFDerivAt F L x:=by
  have H:=D.hasFDerivAt
  have U:=genuine_chart_direction_from_curve H h₁0 H₁ G₁ E₁
  have V:=genuine_chart_direction_from_curve H h₂0 H₂ G₂ E₂
  exact H.congr_fderiv (real_plane_linearMap_eq_from_independent_directions ind U V)

#print axioms genuine_chart_derivative_from_independent_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous
