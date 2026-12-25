import AdS4CFT3.ThermalHairThermalLandscape
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetric Gibbs response from a C¹ conjugate pair

The generating function itself need not be given by a twice-smooth
formula. If its first differential on a neighborhood equals the
measured conjugate observables, continuous differentiability of those
observables is enough for a genuine symmetric Hessian. This separates
what must be proved about the bulk solution from a thermodynamic ansatz.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qConjugateLin : QControl→L[ℝ](QControl→L[ℝ]ℝ) :=
  -(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)-
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma qConjugate_apply (v w : QControl) :
    qConjugateLin v w= -v.1*w.1-v.2*w.2 := by
  simp [qConjugateLin,ContinuousLinearMap.smulRight_apply,smul_eq_mul]

def qConjugateJac (S A : QControl→ℝ) (z : QControl) : QControl→L[ℝ](QControl→L[ℝ]ℝ) :=
  qConjugateLin ∘L (fderiv ℝ S z).prod (fderiv ℝ A z)

lemma qConjugateJac_apply (S A : QControl→ℝ) (z v w : QControl) :
    qConjugateJac S A z v w= -(fderiv ℝ S z v)*w.1-(fderiv ℝ A z v)*w.2 := by
  exact qConjugate_apply ((fderiv ℝ S z v),(fderiv ℝ A z v)) w

/-- All four entries have independent physical meaning in (T,j)
coordinates. The upper and lower off-diagonal entries are not assumed
equal in the hypotheses. -/
theorem gibbs_conjugate_hessian {Q S A : QControl→ℝ} {z : QControl}
    (F : ∀ᶠ w : QControl in 𝓝 z, HasFDerivAt Q (qConjugateLin (S w,A w)) w)
    (S1 : DifferentiableAt ℝ S z) (A1 : DifferentiableAt ℝ A z) :
    HasFDerivAt (fderiv ℝ Q) (qConjugateJac S A z) z ∧ qGradC S z=qGradS A z := by
  let D:=qConjugateJac S A z
  have J : HasFDerivAt (fun w=>qConjugateLin (S w,A w)) D z :=
    qConjugateLin.hasFDerivAt.comp z (S1.hasFDerivAt.prodMk A1.hasFDerivAt)
  refine ⟨J.congr_of_eventuallyEq (F.mono fun _ H=>H.fderiv),?_⟩
  have X:=second_derivative_symmetric_of_eventually F J ((0,1):QControl) ((1,0):QControl)
  change qConjugateJac S A z (0,1) (1,0)=qConjugateJac S A z (1,0) (0,1) at X
  simpa only [qConjugateJac_apply,mul_one,mul_zero,sub_zero,neg_mul,zero_sub,neg_inj,qGradC,qGradS] using X

/-- The Hessian in simultaneous temperature and source directions;
Maxwell symmetry combines the two cross terms to a single coefficient. -/
theorem gibbs_directional_curvature {Q S A : QControl→ℝ} {z : QControl}
    (F : ∀ᶠ w : QControl in 𝓝 z, HasFDerivAt Q (qConjugateLin (S w,A w)) w)
    (S1 : DifferentiableAt ℝ S z) (A1 : DifferentiableAt ℝ A z) (t j : ℝ) :
    fderiv ℝ (fderiv ℝ Q) z (t,j) (t,j)=
      -(qGradS S z)*t^2-2*(qGradC S z)*t*j-(qGradC A z)*j^2 := by
  obtain ⟨H,M⟩:=gibbs_conjugate_hessian F S1 A1
  rw [H.fderiv,qConjugateJac_apply,qGrad_apply,qGrad_apply,←M]; ring

#print axioms gibbs_conjugate_hessian
end
end AdS4CFT3.Scalar.Thermal
