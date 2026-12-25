import AdS4CFT3.TwistedABJMOriginalRowLogDerivative
import AdS4CFT3.TwistedABJMActualCartanRowProductResidual
import Mathlib.Analysis.Calculus.FDeriv.Pi
/-! # Actual off-shell original Jacobian of multiplicative row residuals in log coordinates

The earlier on-shell directional derivative removes the row-factor
diagonal using each solved row=1. At a microscopic *trial* point
that removal is invalid. Here the exact derivative in any regular
logarithmic Cartesian chart retains the actual diagonal of original
rows. The full Fréchet derivative of the original multiplicative
residual is consequently the actual originalJacobian evaluated at
the exponentiated trial roots. This provides the correct matrix for
a quantitative preconditioned Newton contraction, not a continuum
or on-shell substitute.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_offshell_lower_row_log_derivative(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i:Fin N):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t) (.inl i))
      ((originalJacobian k τ Y (lowerTuple z) (upperTuple z)).mulVec w (.inl i)) 0:=by
  classical
  let f(j:Fin N)(t:ℂ):ℂ:=matter Y (rootPath z (logVelocity z w) t (.inr j)/
    rootPath z (logVelocity z w) t (.inl i))
  let g(j:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))
  have fD(j:Fin N):HasDerivAt (f j) (f j 0*g j) 0:=by
    simpa only [f,g,rootPath_at_zero] using pair_matter_log_derivative ny z w i j (R.1 i) (R.2.2 i j)
  have D:=(cs_power_log_derivative (k:=k) z w (.inl i)).mul (finite_product_log_derivative f g fD)
  rw [rootPath_at_zero] at D
  apply D.congr_deriv
  rw [originalJacobian,←Matrix.mulVec_mulVec]
  letI : DecidableEq (Fin N) := Classical.decEq _
  rw [Matrix.mulVec_diagonal,original_lower_log_action]
  change _=lowRow k Y (lowerTuple z) (upperTuple z) i*((k:ℂ)*w (.inl i)+∑j:Fin N,g j)
  have E:lowRow k Y (lowerTuple z) (upperTuple z) i=z (.inl i)^k*(∏j:Fin N,f j 0):=by
    simp [f,rootPath_at_zero,lowRow,lowerTuple,upperTuple]
  rw [E]
  ring

theorem actual_offshell_upper_row_log_derivative(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(j:Fin N):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t) (.inr j))
      ((originalJacobian k τ Y (lowerTuple z) (upperTuple z)).mulVec w (.inr j)) 0:=by
  classical
  let f(i:Fin N)(t:ℂ):ℂ:=matter Y (rootPath z (logVelocity z w) t (.inr j)/
    rootPath z (logVelocity z w) t (.inl i))
  let g(i:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))
  have fD(i:Fin N):HasDerivAt (f i) (f i 0*g i) 0:=by
    simpa only [f,g,rootPath_at_zero] using pair_matter_log_derivative ny z w i j (R.1 i) (R.2.2 i j)
  have D:=((cs_power_log_derivative (k:=k) z w (.inr j)).mul (finite_product_log_derivative f g fD)).const_mul τ
  rw [rootPath_at_zero] at D
  apply D.congr_deriv
  rw [originalJacobian,←Matrix.mulVec_mulVec]
  letI : DecidableEq (Fin N) := Classical.decEq _
  rw [Matrix.mulVec_diagonal,original_upper_log_action]
  change _=highRow k τ Y (lowerTuple z) (upperTuple z) j*((k:ℂ)*w (.inr j)+∑i:Fin N,g i)
  have E:highRow k τ Y (lowerTuple z) (upperTuple z) j=τ*(z (.inr j)^k*(∏i:Fin N,f i 0)):=by
    simp [f,rootPath_at_zero,highRow,lowerTuple,upperTuple]
  rw [E]
  ring

theorem actual_offshell_full_row_log_derivative(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t))
      ((originalJacobian k τ Y (lowerTuple z) (upperTuple z)).mulVec w) 0:=by
  apply hasDerivAt_pi.mpr
  rintro (i|j)
  · exact actual_offshell_lower_row_log_derivative ny z w R i
  · exact actual_offshell_upper_row_log_derivative ny z w R j

theorem actual_trueRows_regular_differentiable(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    DifferentiableAt ℂ (trueRows k τ Y) z:=by
  have proj(u:CoeffIndex N):DifferentiableAt ℂ (fun w:CoeffPoint N=>w u) z:=
    (ContinuousLinearMap.proj u:CoeffPoint N→L[ℂ]ℂ).differentiableAt
  have matterD(i j:Fin N):DifferentiableAt ℂ
      (fun w:CoeffPoint N=>matter Y (w (.inr j)/w (.inl i))) z:=by
    have E:DifferentiableAt ℂ (matter Y) (z (.inr j)/z (.inl i)):=matter_analytic Y _ (R.2.2 i j)
    have H:DifferentiableAt ℂ (fun w:CoeffPoint N=>w (.inr j)/w (.inl i)) z:=by
      simp only [div_eq_mul_inv]
      exact (proj (.inr j)).mul ((proj (.inl i)).inv (R.1 i))
    exact DifferentiableAt.comp (f:=fun w:CoeffPoint N=>w (.inr j)/w (.inl i)) (g:=matter Y) z E H
  have prodD(f:Fin N→CoeffPoint N→ℂ)(D:∀i,DifferentiableAt ℂ (f i) z)(s:Finset (Fin N)):
      DifferentiableAt ℂ (fun w=>∏i∈s,f i w) z:=by
    induction s using Finset.induction_on with
    | empty=>
      simp only [prod_empty]
      exact differentiableAt_const 1
    | insert i s ni ih=>
      simp only [prod_insert ni]
      exact (D i).mul ih
  apply differentiableAt_pi.mpr
  rintro (i|j)
  · change DifferentiableAt ℂ (fun w:CoeffPoint N=>w (.inl i)^k*
      ∏j:Fin N,matter Y (w (.inr j)/w (.inl i))) z
    exact ((proj (.inl i)).pow k).mul (prodD _ (matterD i) univ)
  · change DifferentiableAt ℂ (fun w:CoeffPoint N=>τ*(w (.inr j)^k*
      ∏i:Fin N,matter Y (w (.inr j)/w (.inl i)))) z
    exact (((proj (.inr j)).pow k).mul (prodD _ (fun i=>matterD i j) univ)).const_mul τ

def actualExpCartanLogPoint(l:CoeffPoint N):CoeffPoint N:=fun i=>Complex.exp (l i)

def actualLogMultiplicativeResidual(k:ℕ)(τ:ℂ)(Y:Flavors)(l:CoeffPoint N):CoeffPoint N:=
  trueRows k τ Y (actualExpCartanLogPoint l)-1

def actualExpCartanLogDerivative(l:CoeffPoint N):CoeffPoint N→L[ℂ]CoeffPoint N:=
  ContinuousLinearMap.pi (fun i=>Complex.exp (l i)•(ContinuousLinearMap.proj i:CoeffPoint N→L[ℂ]ℂ))

theorem actual_exp_cartan_log_derivative(l:CoeffPoint N):
    HasFDerivAt actualExpCartanLogPoint (actualExpCartanLogDerivative l) l:=by
  apply hasFDerivAt_pi.mpr
  intro i
  have D:= (Complex.hasDerivAt_exp (l i)).hasFDerivAt.comp l
    (ContinuousLinearMap.proj i:CoeffPoint N→L[ℂ]ℂ).hasFDerivAt
  change HasFDerivAt (fun w:CoeffPoint N=>Complex.exp (w i))
    (Complex.exp (l i)•(ContinuousLinearMap.proj i:CoeffPoint N→L[ℂ]ℂ)) l
  have E:Complex.exp (l i)•(ContinuousLinearMap.proj i:CoeffPoint N→L[ℂ]ℂ)=
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (l i))).comp (ContinuousLinearMap.proj i):=by
    ext w
    change Complex.exp (l i)*w i=w i*Complex.exp (l i)
    ring
  rw [E]
  exact D

theorem actual_log_multiplicative_residual_fderiv_apply
    (ny:∀a,Y a≠0)(l w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))):
    fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w=
      (originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).mulVec w:=by
  let z:=actualExpCartanLogPoint l
  have D:=actual_trueRows_regular_differentiable (k:=k) (τ:=τ) (Y:=Y) z R
  have F:HasFDerivAt (actualLogMultiplicativeResidual k τ Y)
      ((fderiv ℂ (trueRows k τ Y) z).comp (actualExpCartanLogDerivative l)) l:=
    (D.hasFDerivAt.comp l (actual_exp_cartan_log_derivative l)).sub_const 1
  rw [F.fderiv,ContinuousLinearMap.comp_apply]
  have E:actualExpCartanLogDerivative l w=logVelocity z w:=by
    funext i
    rfl
  rw [E]
  have L:=D.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    (rootPath_deriv z (logVelocity z w)) (rootPath_at_zero _ _).symm
  exact L.unique (actual_offshell_full_row_log_derivative ny z w R)

#print axioms actual_offshell_full_row_log_derivative
#print axioms actual_log_multiplicative_residual_fderiv_apply
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
