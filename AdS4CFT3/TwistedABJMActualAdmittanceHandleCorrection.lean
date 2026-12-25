import AdS4CFT3.TwistedABJMActualAdmittanceCandidateCertificate
import AdS4CFT3.TwistedABJMActualHandleRootCorrectionPressure
import AdS4CFT3.TwistedABJMActualSharpPreconditionedDeterminant
/-! # Actual inverse-free candidate handle correction in finite rank

The newly constructed admittance preconditioner controls the genuine
original multiplicative derivative on the full regular log ball.
Consequently determinant comparison and both original Weyl/chiral
factor corrections apply to its certified active vacuum. This
theorem bounds the finite actual log-handle difference, including
the original radial factor, not merely an abstract proxy determinant.
It permits subsequent N^(3/2) pressure transfer from a physical
candidate if its own microscopic handle asymptotic is established.
-/
noncomputable section
open scoped Classical NNReal Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m k:ℕ}{τ:ℂ}{Y:Flavors}

def actualLogHandleAt(k:ℕ)(τ:ℂ)(Y:Flavors)(l:CoeffPoint (m+1)):ℝ:=
  Real.log ‖handleElement k τ Y (lowerTuple (actualExpCartanLogPoint l))
    (upperTuple (actualExpCartanLogPoint l))‖

def actualAdmittanceHandleCorrectionBudget(N:ℕ)(h d s:ℝ)(c:ℝ≥0):ℝ:=
  4*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+
    4*(N:ℝ)^2*h+6*(N:ℝ)^2*(8*h/d)+6*(N:ℝ)^2*(8*h/s)

theorem actual_admittance_candidate_handle_correction(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    {h d s σ ε B:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (s0:0<s)(s1:s≤1)(σ0:0<σ)(ε0:0≤ε)(ε1:ε<1)(B0:0≤B)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (L:∀i j:Fin (m+1),i≠j→s≤|(l (.inl i)).re-(l (.inl j)).re|)
    (R:∀i j:Fin (m+1),i≠j→s≤|(l (.inr i)).re-(l (.inr j)).re|)
    (qCh:8*h/d≤1/2)(qWh:8*h/s≤1/2)
    (Count:actualRadialRowShellPopulationBound l B)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (G:h*((k:ℝ)+2*actualShellSlopeSumBudget B d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualChiralAdmittanceResidualConstant (m+1) k B σ ε*
      (2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+
        2*(1+ε)*actualShellChangeSumBudget B h d)≤(c:ℝ))
    (D:actualChiralAdmittanceResidualConstant (m+1) k B σ ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualChiralAdmittanceResidualConstant (m+1) k B σ ε*ε/(1-(c:ℝ))∧
      |actualLogHandleAt k τ Y y-actualLogHandleAt k τ Y l|≤actualAdmittanceHandleCorrectionBudget (m+1) h d s c:=by
  have Ws:8*h<s:=by
    rw [div_le_iff₀ s0] at qWh
    linarith
  have Weyl:=actual_weyl_center_margin_from_radial_spacing l h0 s0 s1 Ws L R
  obtain ⟨y,hy,V,Dist,Un⟩:=actual_chiral_admittance_shell_candidate hk U ny l h0 h16 d0 d38 σ0 ε0 ε1 B0
    P Weyl Count H E G c1 Q D
  let K:=2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+2*(1+ε)*actualShellChangeSumBudget B h d
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have Reg(w:CoeffPoint (m+1))(hw:w∈closedBall l h):actualLogChartRegular Y w:=
    actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P w hw
  have X(w:CoeffPoint (m+1))(hw:w∈closedBall l h):actualLogChartDistinct w:=
    actual_log_weyl_margin_distinct_ball l (by linarith) Weyl w hw
  have L0:=mem_closedBall_self (x:=l) h0
  have Rows(u:CoeffIndex (m+1)):‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤1+ε:=by
    let a:=trueRows k τ Y (actualExpCartanLogPoint l) u
    have N:‖a-1‖≤ε:=(norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) u).trans E
    change ‖a‖≤_
    calc
      _=‖(a-1)+1‖:=by congr 1;ring
      _≤‖a-1‖+‖(1:ℂ)‖:=norm_add_le _ _
      _≤_:=by rw [norm_one];linarith
  have CB(u:CoeffIndex (m+1)):actualMixedDerivativeRowBudget k τ Y l h d u≤K:=
    actual_shell_derivative_row_budget l B0 h0 d0 d38 (by positivity) Count G Rows u
  obtain ⟨Xinv,XI,XC,XN⟩:=actual_chiral_admittance_preconditioner hk U ny l (Reg l L0) B0 σ0 ε1 H Count E
  have Q':‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-Xinv.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖Xinv‖*K≤(c:ℝ):=by
    rw [XC,sub_self,norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right XN K0).trans Q
  have QB(w:CoeffPoint (m+1))(hw:w∈closedBall l h):
      ‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-Xinv.comp
        (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖₊≤c:=
    actual_mixed_candidate_preconditioned_margin U ny l h0 h16 d0 d38 K0 P CB Xinv Q' w hw
  have Jl:=actual_preconditioned_original_det_nonzero ny l (Reg l L0) Xinv c1 (QB l L0)
  have Jy:=actual_preconditioned_original_det_nonzero ny y (Reg y hy) Xinv c1 (QB y hy)
  have DJ:=actual_preconditioned_original_log_det_comparison_sharp ny l y (Reg l L0) (Reg y hy) Xinv c1 (QB l L0) (QB y hy)
  have Ch:=actual_mixed_chiral_factor_relative_errors U l y h0 h16 d0 d38 hy P
  obtain ⟨WL,WU⟩:=actual_radial_spacing_vector_relative_errors l y h0 (by linarith) s0 s1 hy L R
  have DE:‖y-l‖≤h:=by rw [←dist_eq_norm];exact hy
  have Log:=actual_handle_log_modulus_correction_bound U ny l y (Reg l L0) (Reg y hy) (X l L0) (X y hy)
    Jl Jy DE qCh qWh Ch WL WU
  refine ⟨y,hy,V,Dist,?_⟩
  unfold actualLogHandleAt actualAdmittanceHandleCorrectionBudget
  linarith

#print axioms actual_admittance_candidate_handle_correction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
