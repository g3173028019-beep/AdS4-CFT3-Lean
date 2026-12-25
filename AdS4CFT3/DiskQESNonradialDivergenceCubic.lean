import AdS4CFT3.DiskQESNonradialDivergenceCore

/-! Derivative-level cubic limit after differentiating the exact current. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES
theorem actual_derivative_cubic_limit {A Q : ℝ→ℝ} {a k x : ℝ}
    (HA : HasDerivAt A a x) (HQ : HasDerivAt Q k x) (N : 0≤Q x) :
    Tendsto (fun eps:ℝ=>(deriv (currentProfile eps A Q) x-eps*a)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv (cubicProfile A Q) x)) := by
  have H1:=generic_current_cubic N a
  have P : Continuous (fun eps:ℝ=>sqrt (1+eps^2*Q x)):=by fun_prop
  have D : Tendsto (fun eps:ℝ=>sqrt (1+eps^2*Q x)) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa using P.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have den : Tendsto (fun eps:ℝ=>2*(sqrt (1+eps^2*Q x))^3) (𝓝[≠] (0:ℝ)) (𝓝 2) := by
    simpa using (D.pow 3).const_mul 2
  have H2 : Tendsto (fun eps:ℝ=>A x*k/(2*(sqrt (1+eps^2*Q x))^3)) (𝓝[≠] (0:ℝ)) (𝓝 (A x*k/2)) :=
    tendsto_const_nhds.div den (by norm_num)
  have H:=H1.sub H2
  rw [show -(a*Q x)/2-A x*k/2= -(a*Q x+A x*k)/2 by ring] at H
  rw [(actual_cubic_spatial_derivative HA HQ).deriv]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have O : eps≠0:=by simpa using E
  rw [(actual_current_spatial_derivative HA HQ N eps).deriv]
  have D0 : sqrt (1+eps^2*Q x)≠0 := (sqrt_pos.mpr (by positivity)).ne'
  field_simp [O,D0] <;> ring

theorem actual_two_current_divergence_limit
    {A₁ Q₁ A₂ Q₂ : ℝ→ℝ} {a₁ k₁ a₂ k₂ t φ : ℝ}
    (A1 : HasDerivAt A₁ a₁ t) (K1 : HasDerivAt Q₁ k₁ t) (N1 : 0≤Q₁ t)
    (A2 : HasDerivAt A₂ a₂ φ) (K2 : HasDerivAt Q₂ k₂ φ) (N2 : 0≤Q₂ φ) :
    Tendsto (fun eps:ℝ=>(deriv (currentProfile eps A₁ Q₁) t+deriv (currentProfile eps A₂ Q₂) φ-
      eps*(a₁+a₂))/eps^3) (𝓝[≠] (0:ℝ))
      (𝓝 (deriv (cubicProfile A₁ Q₁) t+deriv (cubicProfile A₂ Q₂) φ)) := by
  apply ((actual_derivative_cubic_limit A1 K1 N1).add (actual_derivative_cubic_limit A2 K2 N2)).congr'
  exact Eventually.of_forall fun eps=>by ring

#print axioms actual_current_spatial_derivative
#print axioms actual_two_current_divergence_limit
end AdS4CFT3.DiskQES
