import AdS4CFT3.DiskQESNonradialCorrectedEulerLimit

/-!
# Actual parameter-dependent angle/radial geometric norm of the corrected graph

The next graph correction h=ε h₀+ε³ h₃ has first partial jets
ε(p₀+ε²p₃), ε(q₀+ε²q₃). The scaled Gram norm is a genuine
polynomial in ε², with cross term from the same metric. We prove
that the norm and its actual coordinate derivative tend to those
of h₀. This supplies, rather than posits, the limit hypotheses
of the derivative-level cubic current expansion.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES
open AnnularRT

def graphRadial (h : ℝ→ℝ→ℝ) (t φ : ℝ) := deriv (fun r=>h r φ) t
def graphAngular (h : ℝ→ℝ→ℝ) (t φ : ℝ) := deriv (h t) φ
def correctedGraph (h k : ℝ→ℝ→ℝ) (eps t φ : ℝ) := eps*h t φ+eps^3*k t φ

def mixedNorm (a p q r s : ℝ) := 2*(a*p*r+q*s/a)
def genericNorm (a p q : ℝ) := a*p^2+q^2/a

theorem corrected_norm_polynomial (eps a p q r s : ℝ):
    genericNorm a (p+eps^2*r) (q+eps^2*s)=
      genericNorm a p q+eps^2*mixedNorm a p q r s+eps^4*genericNorm a r s := by
  unfold genericNorm mixedNorm
  by_cases A:a=0
  · simp [A]
  · field_simp [A] <;>ring

def polynomialNorm (Q C R : ℝ→ℝ) (eps x : ℝ) := Q x+eps^2*C x+eps^4*R x

theorem polynomial_norm_d {Q C R : ℝ→ℝ} {q c r x : ℝ}
    (Q0 : HasDerivAt Q q x) (C0 : HasDerivAt C c x) (R0 : HasDerivAt R r x) (eps : ℝ) :
    HasDerivAt (polynomialNorm Q C R eps) (q+eps^2*c+eps^4*r) x :=
  (Q0.add (C0.const_mul _)).add (R0.const_mul _)

theorem polynomial_norm_limits (Q C R : ℝ→ℝ) (q c r x : ℝ):
    Tendsto (fun eps=>polynomialNorm Q C R eps x) (𝓝[≠] (0:ℝ)) (𝓝 (Q x)) ∧
    Tendsto (fun eps:ℝ=>q+eps^2*c+eps^4*r) (𝓝[≠] (0:ℝ)) (𝓝 q) := by
  have H : Continuous (fun eps=>polynomialNorm Q C R eps x):=by unfold polynomialNorm;fun_prop
  have J : Continuous (fun eps:ℝ=>q+eps^2*c+eps^4*r):=by fun_prop
  constructor
  · simpa [polynomialNorm] using H.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  · simpa using J.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)

def scaledCorrectedNorm (h k : ℝ→ℝ→ℝ) (eps t φ : ℝ) :=
  K t (graphRadial h t φ+eps^2*graphRadial k t φ) (graphAngular h t φ+eps^2*graphAngular k t φ)
def graphNorm (h : ℝ→ℝ→ℝ) (t φ : ℝ) := K t (graphRadial h t φ) (graphAngular h t φ)
def graphMixedNorm (h k : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  mixedNorm (ang t) (graphRadial h t φ) (graphAngular h t φ) (graphRadial k t φ) (graphAngular k t φ)

theorem corrected_graph_norm_eq (h k : ℝ→ℝ→ℝ) (eps t φ : ℝ) :
    scaledCorrectedNorm h k eps t φ =
      graphNorm h t φ+eps^2*graphMixedNorm h k t φ+eps^4*graphNorm k t φ :=
  corrected_norm_polynomial _ _ _ _ _ _

theorem norm_coordinate_jet
    {a p q : ℝ→ℝ} {x a1 p1 q1 : ℝ} (A : a x≠0)
    (HA : HasDerivAt a a1 x) (HP : HasDerivAt p p1 x) (HQ : HasDerivAt q q1 x) :
    DifferentiableAt ℝ (fun x=>genericNorm (a x) (p x) (q x)) x := by
  unfold genericNorm
  exact ((HA.fun_mul (HP.fun_pow 2)).fun_add ((HQ.fun_pow 2).fun_div HA A)).differentiableAt

theorem mixed_coordinate_jet
    {a p q r s : ℝ→ℝ} {x a1 p1 q1 r1 s1 : ℝ} (A : a x≠0)
    (HA : HasDerivAt a a1 x) (HP : HasDerivAt p p1 x) (HQ : HasDerivAt q q1 x)
    (HR : HasDerivAt r r1 x) (HS : HasDerivAt s s1 x) :
    DifferentiableAt ℝ (fun x=>mixedNorm (a x) (p x) (q x) (r x) (s x)) x := by
  unfold mixedNorm
  exact ((((HA.fun_mul HP).fun_mul HR).fun_add ((HQ.fun_mul HS).fun_div HA A)).const_mul 2).differentiableAt

theorem physical_radial_derivative {h k : ℝ→ℝ→ℝ} {t φ : ℝ}
    (H : DifferentiableAt ℝ (fun r=>h r φ) t) (J : DifferentiableAt ℝ (fun r=>k r φ) t) (eps : ℝ) :
    graphRadial (correctedGraph h k eps) t φ =
      eps*(graphRadial h t φ+eps^2*graphRadial k t φ) := by
  unfold graphRadial correctedGraph
  rw [((H.hasDerivAt.const_mul eps).fun_add (J.hasDerivAt.const_mul (eps^3))).deriv]
  ring

theorem physical_angular_derivative {h k : ℝ→ℝ→ℝ} {t φ : ℝ}
    (H : DifferentiableAt ℝ (h t) φ) (J : DifferentiableAt ℝ (k t) φ) (eps : ℝ) :
    graphAngular (correctedGraph h k eps) t φ =
      eps*(graphAngular h t φ+eps^2*graphAngular k t φ) := by
  unfold graphAngular correctedGraph
  rw [((H.hasDerivAt.const_mul eps).fun_add (J.hasDerivAt.const_mul (eps^3))).deriv]
  ring

#print axioms corrected_graph_norm_eq
end AdS4CFT3.DiskQES
