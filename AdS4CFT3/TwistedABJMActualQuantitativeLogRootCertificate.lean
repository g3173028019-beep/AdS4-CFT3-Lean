import AdS4CFT3.TwistedABJMActualOffShellLogJacobian
import AdS4CFT3.TwistedABJMQuantitativeLogRootContractionCore
import AdS4CFT3.TwistedABJMActiveQuotientOrbits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Quantitative nearby *active physical* Bethe root certificate

The regular ball hypothesis excludes matter and Weyl collisions throughout
the chosen Cartesian logarithmic chart. A uniform preconditioned bound on
the derivative of the *original multiplicative* residual together with a
small center correction certifies an actual root in that ball, uniquely
in the chosen labelled log chart. The strict derivative margin also proves
the genuine microscopic Jacobian determinant nonzero, hence the actual
handle nonzero. In particular the certificate does not assume a nearby
root or a nonzero exact handle. It does not yet show that a particular
large-N trial satisfies these uniform inverse and regular-ball estimates.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric Matrix Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualLogChartRegular(Y:Flavors)(l:CoeffPoint N):Prop:=
  configurationRegular Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))

def actualLogChartDistinct(l:CoeffPoint N):Prop:=
  Function.Injective (lowerTuple (actualExpCartanLogPoint l)) ∧
    Function.Injective (upperTuple (actualExpCartanLogPoint l))

theorem actual_log_residual_regular_differentiable(l:CoeffPoint N)(R:actualLogChartRegular Y l):
    DifferentiableAt ℂ (actualLogMultiplicativeResidual k τ Y) l:=
  (((actual_trueRows_regular_differentiable (k:=k) (τ:=τ) (actualExpCartanLogPoint l) R).hasFDerivAt.comp l
    (actual_exp_cartan_log_derivative l)).sub_const 1).differentiableAt

theorem actual_log_residual_zero_iff(l:CoeffPoint N):
    actualLogMultiplicativeResidual k τ Y l=0↔
      solutions k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l)):=by
  change trueRows k τ Y (actualExpCartanLogPoint l)-1=0↔_
  rw [sub_eq_zero]
  constructor
  · intro E
    exact ⟨fun i=>congrFun E (.inl i),fun j=>congrFun E (.inr j)⟩
  · exact trueRows_at_vacuum

theorem preconditioned_original_derivative_injective(ny:∀a,Y a≠0)(l:CoeffPoint N)
    (R:actualLogChartRegular Y l)(B:CoeffPoint N→L[ℂ]CoeffPoint N)
    {c:ℝ≥0}(c1:c<1)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c):
    Function.Injective ((originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l))).mulVec):=by
  let F':=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l
  let A:=ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp F'
  have c1r:(c:ℝ)<1:=by exact_mod_cast c1
  have normA:‖A‖≤(c:ℝ):=Q
  have ker(w:CoeffPoint N)(E:F' w=0):w=0:=by
    have W:A w=w:=by simp [A,E]
    have H:‖w‖≤(c:ℝ)*‖w‖:=by
      calc
        _=‖A w‖:=by rw [W]
        _≤‖A‖*‖w‖:=A.le_opNorm _
        _≤_:=mul_le_mul_of_nonneg_right normA (norm_nonneg _)
    have P:‖w‖=0:=by
      by_contra nz
      have Wp:0<‖w‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm nz)
      have L:=mul_pos (sub_pos.mpr c1r) Wp
      nlinarith
    exact norm_eq_zero.mp P
  intro x y E
  have DE:F' x=F' y:=by
    dsimp [F']
    rw [actual_log_multiplicative_residual_fderiv_apply ny l x R,actual_log_multiplicative_residual_fderiv_apply ny l y R]; exact E
  exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,DE,sub_self]))

theorem actual_preconditioned_original_handle_nonzero(ny:∀a,Y a≠0)(l:CoeffPoint N)
    (R:actualLogChartRegular Y l)(X:actualLogChartDistinct l)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c):
    handleElement k τ Y (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l))≠0:=by
  have I:=preconditioned_original_derivative_injective ny l R B c1 Q
  have DJ:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l))).det≠0:=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp I))
  unfold handleElement
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ DJ)) (actual_chiralNumerator_nonzero R))
    (pow_ne_zero _ (genuine_full_denominator_nonzero X.1 X.2 R))

theorem actual_log_candidate_active_root_certificate(ny:∀a,Y a≠0)(l:CoeffPoint N)
    {r:ℝ}(r0:0≤r){c:ℝ≥0}(c1:c<1)(B:CoeffPoint N→L[ℂ]CoeffPoint N)
    (BI:Function.Injective B)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*r)
    (R:∀y∈closedBall l r,actualLogChartRegular Y y)
    (X:∀y∈closedBall l r,actualLogChartDistinct y)
    (Q:∀y∈closedBall l r,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) y)‖₊≤c):
    ∃y∈closedBall l r,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      ∀z∈closedBall l r,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  obtain ⟨y,hy,Fy,P,U⟩:=preconditioned_closed_ball_derivative_certificate
    (actualLogMultiplicativeResidual k τ Y) B BI l r0 c1 D
    (fderiv ℂ (actualLogMultiplicativeResidual k τ Y))
    (fun z hz=>(actual_log_residual_regular_differentiable z (R z hz)).hasFDerivAt) Q
  have S:solutions k τ Y (lowerTuple (actualExpCartanLogPoint y))
    (upperTuple (actualExpCartanLogPoint y)):=(actual_log_residual_zero_iff y).mp Fy
  have V:OriginalRegularVacuum k τ Y (actualExpCartanLogPoint y):=
    ⟨(X y hy).1,(X y hy).2,R y hy,S⟩
  have H:=actual_preconditioned_original_handle_nonzero ny y (R y hy) (X y hy) B c1 (Q y hy)
  exact ⟨y,hy,⟨V,H⟩,P,fun z hz Sz=>U z hz ((actual_log_residual_zero_iff z).mpr Sz)⟩

#print axioms actual_preconditioned_original_handle_nonzero
#print axioms actual_log_candidate_active_root_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
