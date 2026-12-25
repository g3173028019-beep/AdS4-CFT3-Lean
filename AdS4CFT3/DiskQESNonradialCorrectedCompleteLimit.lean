import AdS4CFT3.DiskQESNonradialCorrectedGraphResidual

/-!
# Complete derivative-level cubic QES residual for a true corrected graph

This final composition applies the verified polynomial norm limits and
actual nonlinear currents to an actual h+ε² k graph. In particular,
the source-corrected radial and angular currents, after differentiating
in their own spatial variable, cancel to o(ε³) if k solves the
linear Jacobi equation forced by the cubic divergence of h.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES

def cubicGraphEuler (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  deriv (cubicProfile (fun x=>linearRadial h x φ) (fun x=>graphNorm h x φ)) t+
  deriv (cubicProfile (linearAngular h t) (graphNorm h t)) φ

theorem corrected_polynomial_current_limit {A B Q C R : ℝ→ℝ} {x : ℝ}
    (HA : DifferentiableAt ℝ A x) (HB : DifferentiableAt ℝ B x)
    (HQ : DifferentiableAt ℝ Q x) (HC : DifferentiableAt ℝ C x) (HR : DifferentiableAt ℝ R x)
    (N : ∀eps,0≤polynomialNorm Q C R eps x):
    Tendsto (fun eps:ℝ=>(deriv (correctedCurrent eps A B (polynomialNorm Q C R)) x-
        eps*deriv A x)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv B x+deriv (cubicProfile A Q) x)) := by
  obtain ⟨LQ,LK⟩:=polynomial_norm_limits Q C R (deriv Q x) (deriv C x) (deriv R x) x
  have D (eps:ℝ):HasDerivAt (polynomialNorm Q C R eps)
      (deriv Q x+eps^2*deriv C x+eps^4*deriv R x) x :=
    polynomial_norm_d HQ.hasDerivAt HC.hasDerivAt HR.hasDerivAt eps
  have H:=corrected_cubic_limit HA.hasDerivAt HB.hasDerivAt D N LQ LK
  rw [(actual_cubic_spatial_derivative HA.hasDerivAt HQ.hasDerivAt).deriv]
  convert H using 1 <;>ring

theorem physical_radial_corrected_limit {h k : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) (J : InteriorGraphJets k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(deriv (fun x=>physicalRadialCurrent (correctedGraph h k eps) x φ) t-
        eps*deriv (fun x=>linearRadial h x φ) t)/eps^3)
      (𝓝[≠] (0:ℝ))
      (𝓝 (deriv (fun x=>linearRadial k x φ) t+
        deriv (cubicProfile (fun x=>linearRadial h x φ) (fun x=>graphNorm h x φ)) t)) := by
  have E : (fun eps x=>scaledCorrectedNorm h k eps x φ)=
      polynomialNorm (fun x=>graphNorm h x φ) (fun x=>graphMixedNorm h k x φ) (fun x=>graphNorm k x φ):=by
    funext eps x;exact corrected_graph_norm_eq h k eps x φ
  have N (eps:ℝ):0≤polynomialNorm (fun x=>graphNorm h x φ) (fun x=>graphMixedNorm h k x φ)
      (fun x=>graphNorm k x φ) eps t:=by
    rw [←E];exact K_nonneg T _ _
  have L:=corrected_polynomial_current_limit (linear_radial_diff H T φ) (linear_radial_diff J T φ)
    (graph_norm_radial_diff H T φ) (graph_mixed_radial_diff H J T φ) (graph_norm_radial_diff J T φ) N
  apply L.congr
  intro eps
  rw [corrected_radial_divergence_eq H J T φ eps,E]

theorem physical_angular_corrected_limit {h k : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) (J : InteriorGraphJets k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(deriv (physicalAngularCurrent (correctedGraph h k eps) t) φ-
        eps*deriv (linearAngular h t) φ)/eps^3)
      (𝓝[≠] (0:ℝ))
      (𝓝 (deriv (linearAngular k t) φ+
        deriv (cubicProfile (linearAngular h t) (graphNorm h t)) φ)) := by
  have E : (fun eps=>scaledCorrectedNorm h k eps t)=
      polynomialNorm (graphNorm h t) (graphMixedNorm h k t) (graphNorm k t):=by
    funext eps x;exact corrected_graph_norm_eq h k eps t x
  have N (eps:ℝ):0≤polynomialNorm (graphNorm h t) (graphMixedNorm h k t) (graphNorm k t) eps φ:=by
    rw [←E];exact K_nonneg T _ _
  have L:=corrected_polynomial_current_limit (linear_angular_diff H T φ) (linear_angular_diff J T φ)
    (graph_norm_angular_diff H T φ) (graph_mixed_angular_diff H J T φ) (graph_norm_angular_diff J T φ) N
  apply L.congr
  intro eps
  rw [corrected_angular_divergence_eq H J T φ eps,E]

theorem physical_corrected_Euler_limit {h k : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) (J : InteriorGraphJets k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (correctedGraph h k eps) t φ-
        eps*Angular.jacobiPDE h t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (Angular.jacobiPDE k t φ+cubicGraphEuler h t φ)) := by
  have L:=(physical_radial_corrected_limit H J T φ).add (physical_angular_corrected_limit H J T φ)
  rw [jacobi_divergence h t φ,jacobi_divergence k t φ]
  have E : deriv (fun x=>linearRadial k x φ) t+
      deriv (cubicProfile (fun x=>linearRadial h x φ) (fun x=>graphNorm h x φ)) t+
      (deriv (linearAngular k t) φ+deriv (cubicProfile (linearAngular h t) (graphNorm h t)) φ)=
      deriv (fun x=>linearRadial k x φ) t+deriv (linearAngular k t) φ+cubicGraphEuler h t φ:=by
    unfold cubicGraphEuler;ring
  rw [E] at L
  apply L.congr;intro eps
  unfold nonlinearGraphEuler
  ring

theorem physical_corrected_QES_residual {h k : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) (J : InteriorGraphJets k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ j : ℝ)
    (F : Angular.jacobiPDE h t φ=j) (C : Angular.jacobiPDE k t φ= -cubicGraphEuler h t φ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (correctedGraph h k eps) t φ-eps*j)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have L:=physical_corrected_Euler_limit H J T φ
  rw [F,C,neg_add_cancel] at L
  exact L

#print axioms physical_corrected_QES_residual
end AdS4CFT3.DiskQES
