import AdS4CFT3.DiskQESNonradialFeedbackGraphPolynomial
import AdS4CFT3.DiskQESNonradialCorrectedCompleteLimit

/-!
# True geometric cubic Euler limit with a nonzero second shape

For εh+ε²k+ε³l, the actual nonlinear Euler operator has
linear ε and ε² Jacobi terms and cubic limit Jacobi(l)+
the genuine cubic Euler functional of h. This theorem is a
derivative-level statement about the exact physical graph,
not just expansion of its area density. Consequently it can
be combined with the genuine first Hessian source feedback,
without dropping the physically required ε² shape correction.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES
open AnnularRT

theorem feedback_polynomial_current_limit {A B C Q R S V W : ℝ→ℝ} {x : ℝ}
    (HA : DifferentiableAt ℝ A x) (HB : DifferentiableAt ℝ B x) (HC : DifferentiableAt ℝ C x)
    (HQ : DifferentiableAt ℝ Q x) (HR : DifferentiableAt ℝ R x) (HS : DifferentiableAt ℝ S x)
    (HV : DifferentiableAt ℝ V x) (HW : DifferentiableAt ℝ W x)
    (N : ∀eps,0≤feedbackNormPolynomial Q R S V W eps x):
    Tendsto (fun eps:ℝ=>
      (deriv (currentProfile eps (fun x=>A x+eps*B x+eps^2*C x)
        (feedbackNormPolynomial Q R S V W eps)) x-eps*deriv A x-eps^2*deriv B x)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv C x+deriv (cubicProfile A Q) x)) := by
  let aD:=fun eps:ℝ=>deriv A x+eps*deriv B x+eps^2*deriv C x
  let qD:=fun eps:ℝ=>deriv Q x+eps*deriv R x+eps^2*deriv S x+eps^3*deriv V x+eps^4*deriv W x
  have DA (eps:ℝ):HasDerivAt (fun x=>A x+eps*B x+eps^2*C x) (aD eps) x:=
    (HA.hasDerivAt.fun_add (HB.hasDerivAt.const_mul eps)).fun_add (HC.hasDerivAt.const_mul (eps^2))
  have DQ (eps:ℝ):HasDerivAt (feedbackNormPolynomial Q R S V W eps) (qD eps) x:=
    feedback_norm_polynomial_d HQ.hasDerivAt HR.hasDerivAt HS.hasDerivAt HV.hasDerivAt HW.hasDerivAt eps
  obtain ⟨LQ,LK⟩:=feedback_norm_polynomial_limits Q R S V W (deriv Q x) (deriv R x) (deriv S x) (deriv V x) (deriv W x) x
  have PA:Continuous (fun eps:ℝ=>A x+eps*B x+eps^2*C x):=by fun_prop
  have Pa:Continuous aD:=by unfold aD;fun_prop
  have LA:Tendsto (fun eps:ℝ=>A x+eps*B x+eps^2*C x) (𝓝[≠] (0:ℝ)) (𝓝 (A x)):=by
    simpa using PA.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have La:Tendsto aD (𝓝[≠] (0:ℝ)) (𝓝 (deriv A x)):=by
    simpa [aD] using Pa.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have H:=(perturbed_spatial_current_cubic DA DQ N LA La LQ LK).const_add (deriv C x)
  rw [←(actual_cubic_spatial_derivative HA.hasDerivAt HQ.hasDerivAt).deriv] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have Z:eps≠0:=by simpa using E
  unfold aD
  field_simp [Z] <;>ring

theorem feedback_graph_radial_limit {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    (J : InteriorGraphJets k) (L : InteriorGraphJets l) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(deriv (fun x=>physicalRadialCurrent (feedbackGraph h k l eps) x φ) t-
      eps*deriv (fun x=>linearRadial h x φ) t-eps^2*deriv (fun x=>linearRadial k x φ) t)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv (fun x=>linearRadial l x φ) t+
        deriv (cubicProfile (fun x=>linearRadial h x φ) (fun x=>graphNorm h x φ)) t)) := by
  have P:(fun eps x=>feedbackNorm h k l eps x φ)=
      feedbackNormPolynomial (fun x=>graphNorm h x φ) (fun x=>graphMixedNorm h k x φ)
        (fun x=>graphNorm k x φ+graphMixedNorm h l x φ)
        (fun x=>graphMixedNorm k l x φ) (fun x=>graphNorm l x φ):=by
    funext eps x;exact feedback_norm_polynomial_exact h k l eps x φ
  have N (eps:ℝ):0≤feedbackNormPolynomial (fun x=>graphNorm h x φ) (fun x=>graphMixedNorm h k x φ)
        (fun x=>graphNorm k x φ+graphMixedNorm h l x φ)
        (fun x=>graphMixedNorm k l x φ) (fun x=>graphNorm l x φ) eps t:=by
    rw [←P];exact K_nonneg T _ _
  have A:=feedback_polynomial_current_limit (linear_radial_diff H T φ) (linear_radial_diff J T φ)
    (linear_radial_diff L T φ) (graph_norm_radial_diff H T φ) (graph_mixed_radial_diff H J T φ)
    ((graph_norm_radial_diff J T φ).add (graph_mixed_radial_diff H L T φ))
    (graph_mixed_radial_diff J L T φ) (graph_norm_radial_diff L T φ) N
  apply A.congr
  intro eps
  have E:deriv (fun x=>physicalRadialCurrent (feedbackGraph h k l eps) x φ) t=
      deriv (currentProfile eps (fun x=>linearRadial h x φ+eps*linearRadial k x φ+eps^2*linearRadial l x φ)
        (fun x=>feedbackNorm h k l eps x φ)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using (feedback_physical_current_forms H J L X φ eps).1
  rw [E,congrFun P eps];rfl

theorem feedback_graph_angular_limit {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    (J : InteriorGraphJets k) (L : InteriorGraphJets l) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(deriv (physicalAngularCurrent (feedbackGraph h k l eps) t) φ-
      eps*deriv (linearAngular h t) φ-eps^2*deriv (linearAngular k t) φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv (linearAngular l t) φ+deriv (cubicProfile (linearAngular h t) (graphNorm h t)) φ)) := by
  have P:(fun eps=>feedbackNorm h k l eps t)=
      feedbackNormPolynomial (graphNorm h t) (graphMixedNorm h k t)
        (fun φ=>graphNorm k t φ+graphMixedNorm h l t φ)
        (graphMixedNorm k l t) (graphNorm l t):=by
    funext eps x;exact feedback_norm_polynomial_exact h k l eps t x
  have N (eps:ℝ):0≤feedbackNormPolynomial (graphNorm h t) (graphMixedNorm h k t)
        (fun φ=>graphNorm k t φ+graphMixedNorm h l t φ)
        (graphMixedNorm k l t) (graphNorm l t) eps φ:=by
    rw [←P];exact K_nonneg T _ _
  have A:=feedback_polynomial_current_limit (linear_angular_diff H T φ) (linear_angular_diff J T φ)
    (linear_angular_diff L T φ) (graph_norm_angular_diff H T φ) (graph_mixed_angular_diff H J T φ)
    ((graph_norm_angular_diff J T φ).add (graph_mixed_angular_diff H L T φ))
    (graph_mixed_angular_diff J L T φ) (graph_norm_angular_diff L T φ) N
  apply A.congr
  intro eps
  have E:physicalAngularCurrent (feedbackGraph h k l eps) t=
      currentProfile eps (fun x=>linearAngular h t x+eps*linearAngular k t x+eps^2*linearAngular l t x)
        (feedbackNorm h k l eps t):=funext fun x=>(feedback_physical_current_forms H J L T x eps).2
  rw [E,congrFun P eps];rfl

theorem feedback_graph_cubic_euler_limit {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    (J : InteriorGraphJets k) (L : InteriorGraphJets l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph h k l eps) t φ-
      eps*Angular.jacobiPDE h t φ-eps^2*Angular.jacobiPDE k t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (Angular.jacobiPDE l t φ+cubicGraphEuler h t φ)) := by
  have A:=(feedback_graph_radial_limit H J L T φ).add (feedback_graph_angular_limit H J L T φ)
  rw [jacobi_divergence h t φ,jacobi_divergence k t φ,jacobi_divergence l t φ]
  have E:deriv (fun x=>linearRadial l x φ) t+
        deriv (cubicProfile (fun x=>linearRadial h x φ) (fun x=>graphNorm h x φ)) t+
        (deriv (linearAngular l t) φ+deriv (cubicProfile (linearAngular h t) (graphNorm h t)) φ)=
      deriv (fun x=>linearRadial l x φ) t+deriv (linearAngular l t) φ+cubicGraphEuler h t φ:=by
    unfold cubicGraphEuler;ring
  rw [E] at A
  apply A.congr
  intro eps;unfold nonlinearGraphEuler;ring

#print axioms feedback_polynomial_current_limit
#print axioms feedback_graph_cubic_euler_limit
end AdS4CFT3.DiskQES
