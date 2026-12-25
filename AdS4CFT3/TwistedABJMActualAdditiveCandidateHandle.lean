import AdS4CFT3.TwistedABJMActualAdditiveHandleLogCorrection
import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCandidate
import AdS4CFT3.TwistedABJMActualAdmittanceHandleCorrection
/-! # Complete true handle correction at the certified fixed-integer root

The sharper additive residual certificate realizes the original
strict-strip Bethe root at specified integers. At the candidate,
ordinary off-shell determinant row multipliers differ from the
actual log J by the exact real additive residual; at the root that
correction vanishes. Combined with the sharp O(N) preconditioned
log-J determinant and the genuine chiral, Weyl and radial factors,
this gives an explicit finite modulus-log bound
 4N C(c)+4N ε+4N² h+48N² h/d+48N² h/s,
valid for the true handle, with C=log(1+c)−log(1−c).
At h=O(N^(-3/2)), ε_add=O(N^(-5/2)), d>0 and s≳N^(-1/2),
every term is O(N) or smaller, pressure-subleading to N√N.
No result about the full signed sum is inferred.
-/
noncomputable section
open scoped Classical Topology NNReal Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Matrix Finset Metric Set
variable {N k:ℕ}

private theorem actual_det_diagonal_irrel {I:Type*}[Fintype I](d:I→ℂ)(e1 e2:DecidableEq I):
    @Matrix.det I e1 inferInstance ℂ inferInstance (@Matrix.diagonal I ℂ e2 inferInstance d)=∏i,d i:=by
  have h:e2=e1:=Subsingleton.elim _ _
  subst e2
  exact @Matrix.det_diagonal I e1 inferInstance ℂ inferInstance d

theorem actual_principal_ordinary_det_nonzero(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l):
    (originalJacobian k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0:=by
  let Y:=actualPhysicalAngleFugacity θ
  let z:=actualExpCartanLogPoint l
  let rows:=diagonalRows k (Complex.exp η) Y (lowerTuple z) (upperTuple z)
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  rw [originalJacobian,Matrix.det_mul,actual_det_diagonal_irrel]
  change (∏u:CoeffIndex N,rows u)*J.det≠0
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun u _=>?_) (actual_principal_original_log_det_nonzero hk θ l H)
  have Eq:rows u=trueRows k (Complex.exp η) Y z u:=by cases u <;>rfl
  rw [Eq,←actual_principal_cartan_log_exponential k η θ l H u]
  exact Complex.exp_ne_zero _

def actualAdditiveHandleCorrectionBudget(N:ℕ)(h d s ε:ℝ)(c:ℝ≥0):ℝ:=
  4*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+4*(N:ℝ)*ε+
    4*(N:ℝ)^2*h+6*(N:ℝ)^2*(8*h/d)+6*(N:ℝ)^2*(8*h/s)

def actualPrincipalHandleLog(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(l:CoeffPoint N):ℝ:=
  Real.log ‖handleElement k (Complex.exp η) (actualPhysicalAngleFugacity θ)
    (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))‖

theorem actual_principal_additive_candidate_handle(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)(l:CoeffPoint N)
    {h d s B σ ε:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (s0:0<s)(s1:s≤1)(B0:0≤B)(σ0:0<σ)(ε0:0≤ε)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) l (d+8*h))
    (L:∀i j:Fin N,i≠j→s≤|(l (.inl i)).re-(l (.inl j)).re|)
    (R:∀i j:Fin N,i≠j→s≤|(l (.inr i)).re-(l (.inr j)).re|)
    (qCh:8*h/d≤1/2)(qWh:8*h/s≤1/2)
    (Count:actualRadialRowShellPopulationBound l B)
    (Strip:∀w∈closedBall l h,actualPrincipalCartanStrip θ w)
    (Sig:∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ) (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (E:‖actualPrincipalAdditiveResidual k η θ n l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualPrincipalAdditiveInverseConstant N k B σ*(2*actualShellChangeSumBudget B h d)≤(c:ℝ))
    (D:actualPrincipalAdditiveInverseConstant N k B σ*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint y)∧
      actualPrincipalIntegerLabel k η θ y n∧‖y-l‖≤actualPrincipalAdditiveInverseConstant N k B σ*ε/(1-(c:ℝ))∧
      |actualPrincipalHandleLog k η θ y-actualPrincipalHandleLog k η θ l|≤actualAdditiveHandleCorrectionBudget N h d s ε c:=by
  have Ws:8*h<s:=by
    rw [div_le_iff₀ s0] at qWh
    linarith
  have Weyl:=actual_weyl_center_margin_from_radial_spacing l h0 s0 s1 Ws L R
  obtain ⟨y,hy,V,Ly,Dist,Uni⟩:=actual_principal_additive_shell_candidate hk η θ n l h0 h16 d0 d38 B0 σ0 ε0
    P Weyl Count Strip Sig E c1 Q D
  let F:=actualPrincipalAdditiveResidual k η θ n
  let K:=2*actualShellChangeSumBudget B h d
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have Hl:=Strip l (mem_closedBall_self h0)
  have Hy:=Strip y hy
  obtain ⟨X,XI,XC,XN⟩:=actual_principal_additive_preconditioner hk η θ n l Hl B0 σ0 Sig Count
  have QB(w:CoeffPoint N)(hw:w∈closedBall l h):
      ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F w)‖₊≤c:=by
    have V:‖fderiv ℂ F w-fderiv ℂ F l‖≤K:=
      actual_principal_additive_shell_variation k η θ n l w h0 h16 d0 d38 B0 P Count Hl (Strip w hw) hw
    have E':‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F w)‖≤
        ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F l)‖+‖X‖*K:=
      preconditioned_derivative_change_from_center X _ _ V
    rw [show X.comp (fderiv ℂ F l)=ContinuousLinearMap.id ℂ _ from XC,sub_self,norm_zero,zero_add] at E'
    exact_mod_cast E'.trans ((mul_le_mul_of_nonneg_right XN K0).trans Q)
  have J:=actual_additive_original_det_shift_to_root hk η θ n l y Hl Hy Ly E X c1 (QB l (mem_closedBall_self h0)) (QB y hy)
  have Jl:=actual_principal_ordinary_det_nonzero hk η θ l Hl
  have Jy:=actual_principal_ordinary_det_nonzero hk η θ y Hy
  have U:=actual_angle_fugacity_unit θ
  have ny:∀a,actualPhysicalAngleFugacity θ a≠0:=fun _=>Complex.exp_ne_zero _
  have Ch:=actual_mixed_chiral_factor_relative_errors U l y h0 h16 d0 d38 hy P
  obtain ⟨WL,WU⟩:=actual_radial_spacing_vector_relative_errors l y h0 (by linarith) s0 s1 hy L R
  have DE:‖y-l‖≤h:=by rw [←dist_eq_norm];exact hy
  have Xl:=actual_log_weyl_margin_distinct_ball l (by linarith : h≤1/2) Weyl l (mem_closedBall_self h0)
  have Xy:=actual_log_weyl_margin_distinct_ball l (by linarith : h≤1/2) Weyl y hy
  have Log:=actual_handle_log_modulus_correction_bound U ny l y
    (actual_principal_strip_original_regular θ l Hl) (actual_principal_strip_original_regular θ y Hy)
    Xl Xy Jl Jy DE qCh qWh Ch WL WU
  refine ⟨y,hy,V,Ly,Dist,?_⟩
  unfold actualPrincipalHandleLog actualAdditiveHandleCorrectionBudget
  linarith

#print axioms actual_principal_additive_candidate_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
