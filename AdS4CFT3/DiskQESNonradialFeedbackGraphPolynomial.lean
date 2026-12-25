import AdS4CFT3.DiskQESNonradialCorrectedGraphResidual
import AdS4CFT3.DiskQESNonradialPerturbedCurrentCubic

/-!
# Literal three-coefficient nonradial QES shape polynomial

When physical bulk entropy depends on shape, the natural
perturbation is εh+ε²k+ε³l. The full gradient and its norm
are computed exactly, retaining the ε and ε² cross terms
in the rescaled norm rather than discarding the entropy
feedback-induced second shape. Its actual nonlinear currents
are thus the exact rational current profiles with positive
norm and polynomial spatial derivative jets.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES
open AnnularRT

def feedbackGraph (h k l : ℝ→ℝ→ℝ) (eps t φ : ℝ) := eps*h t φ+eps^2*k t φ+eps^3*l t φ

def feedbackScaledR (h k l : ℝ→ℝ→ℝ) (eps t φ : ℝ) :=
  graphRadial h t φ+eps*graphRadial k t φ+eps^2*graphRadial l t φ

def feedbackScaledA (h k l : ℝ→ℝ→ℝ) (eps t φ : ℝ) :=
  graphAngular h t φ+eps*graphAngular k t φ+eps^2*graphAngular l t φ

theorem feedback_graph_radial {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    (L : InteriorGraphJets l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    graphRadial (feedbackGraph h k l eps) t φ=eps*feedbackScaledR h k l eps t φ := by
  have A:=((H.p0 t T φ).hasDerivAt.const_mul eps).fun_add ((J.p0 t T φ).hasDerivAt.const_mul (eps^2))
  have B:=A.fun_add ((L.p0 t T φ).hasDerivAt.const_mul (eps^3))
  unfold graphRadial feedbackGraph feedbackScaledR
  rw [B.deriv];unfold graphRadial;ring

theorem feedback_graph_angular {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    (L : InteriorGraphJets l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    graphAngular (feedbackGraph h k l eps) t φ=eps*feedbackScaledA h k l eps t φ := by
  have A:=((H.q0 t T φ).hasDerivAt.const_mul eps).fun_add ((J.q0 t T φ).hasDerivAt.const_mul (eps^2))
  have B:=A.fun_add ((L.q0 t T φ).hasDerivAt.const_mul (eps^3))
  unfold graphAngular feedbackGraph feedbackScaledA
  rw [B.deriv];unfold graphAngular;ring

def feedbackNormPolynomial (Q C R S V : ℝ→ℝ) (eps x : ℝ) :=
  Q x+eps*C x+eps^2*R x+eps^3*S x+eps^4*V x

def feedbackNorm (h k l : ℝ→ℝ→ℝ) (eps t φ : ℝ) :=
  K t (feedbackScaledR h k l eps t φ) (feedbackScaledA h k l eps t φ)

theorem feedback_norm_polynomial_exact (h k l : ℝ→ℝ→ℝ) (eps t φ : ℝ):
    feedbackNorm h k l eps t φ=
      graphNorm h t φ+eps*graphMixedNorm h k t φ+
      eps^2*(graphNorm k t φ+graphMixedNorm h l t φ)+
      eps^3*graphMixedNorm k l t φ+eps^4*graphNorm l t φ := by
  unfold feedbackNorm feedbackScaledR feedbackScaledA graphNorm graphMixedNorm mixedNorm K
  ring

theorem feedback_norm_polynomial_d {Q C R S V : ℝ→ℝ} {x q c r s v : ℝ}
    (A : HasDerivAt Q q x) (B : HasDerivAt C c x) (D : HasDerivAt R r x)
    (E : HasDerivAt S s x) (F : HasDerivAt V v x) (eps : ℝ):
    HasDerivAt (feedbackNormPolynomial Q C R S V eps)
      (q+eps*c+eps^2*r+eps^3*s+eps^4*v) x :=
  ((((A.fun_add (B.const_mul eps)).fun_add (D.const_mul (eps^2))).fun_add
    (E.const_mul (eps^3))).fun_add (F.const_mul (eps^4)))

theorem feedback_norm_polynomial_limits (Q C R S V : ℝ→ℝ) (q c r s v x : ℝ):
    Tendsto (fun eps=>feedbackNormPolynomial Q C R S V eps x) (𝓝[≠] (0:ℝ)) (𝓝 (Q x)) ∧
    Tendsto (fun eps=>q+eps*c+eps^2*r+eps^3*s+eps^4*v) (𝓝[≠] (0:ℝ)) (𝓝 q) := by
  have A:Continuous (fun eps:ℝ=>feedbackNormPolynomial Q C R S V eps x):=by unfold feedbackNormPolynomial;fun_prop
  have B:Continuous (fun eps:ℝ=>q+eps*c+eps^2*r+eps^3*s+eps^4*v):=by fun_prop
  constructor
  · have H:=A.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
    simpa [feedbackNormPolynomial] using H
  · have H:=B.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
    simpa using H

theorem feedback_physical_current_forms {h k l : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    (J : InteriorGraphJets k) (L : InteriorGraphJets l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    physicalRadialCurrent (feedbackGraph h k l eps) t φ=
      currentProfile eps (fun x=>linearRadial h x φ+eps*linearRadial k x φ+eps^2*linearRadial l x φ)
        (fun x=>feedbackNorm h k l eps x φ) t ∧
    physicalAngularCurrent (feedbackGraph h k l eps) t φ=
      currentProfile eps (fun x=>linearAngular h t x+eps*linearAngular k t x+eps^2*linearAngular l t x)
        (feedbackNorm h k l eps t) φ := by
  have P:=feedback_graph_radial H J L T φ eps
  have Q:=feedback_graph_angular H J L T φ eps
  have E (p q : ℝ):K t (eps*p) (eps*q)=eps^2*K t p q:=by unfold K;ring
  constructor
  · unfold physicalRadialCurrent;rw [P,Q]
    unfold radialMomentum gramRoot currentProfile feedbackNorm linearRadial
    rw [E];unfold feedbackScaledR;ring
  · unfold physicalAngularCurrent;rw [P,Q]
    unfold angularMomentum gramRoot currentProfile feedbackNorm linearAngular
    rw [E];unfold feedbackScaledA;ring

#print axioms feedback_norm_polynomial_exact
#print axioms feedback_physical_current_forms
end AdS4CFT3.DiskQES
