import AdS4CFT3.TwistedABJMActualPairedProfileLinkMargin
import AdS4CFT3.TwistedABJMActualQuadraticStaircaseCertificate
import AdS4CFT3.TwistedABJMActualRadialShellSpacing
import AdS4CFT3.TwistedABJMActualCandidateRootHandlePressureTransfer
/-! # Actual paired-mesh candidate with all local geometric inputs explicit

For paired real log positions x_i and relative angles δ_i, a
common strict four-sine margin σ implies actual sign chamber,
local dissipative staircase margin and compact chiral clearance.
A true radial mesh separation s gives the exact Weyl ball margin
and shell count 2(1+1/s). Adjacent radial differences ≤L are
enough for the graph inverse independently of the total diameter.
Only actual Bethe residual and scalar smallness remain to certify
a genuine nearby Weyl-active finite-rank vacuum. This is not an
assertion that a particular continuum saddle satisfies those residuals.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m k:ℕ}{τ:ℂ}

def actualUniformPairedAngleChamber(θ:Fin 4→ℝ)(lo hi σ:ℝ):Prop:=
  ∀t:ℝ,lo≤t→t≤hi→
    Real.sin (t-θ 0)≤ -σ∧Real.sin (t-θ 1)≤ -σ∧
    σ≤Real.sin (t+θ 2)∧σ≤Real.sin (t+θ 3)

theorem actual_uniform_chamber_strict(θ:Fin 4→ℝ){lo hi σ:ℝ}(s0:0<σ)
    (H:actualUniformPairedAngleChamber θ lo hi σ):
    actualStrictPairedAngleChamber θ lo hi σ:=by
  intro t l h
  have P:=H t l h
  exact ⟨P.1,by linarith [P.2.1],by linarith [P.2.2.1],by linarith [P.2.2.2]⟩

theorem actual_uniform_letter_sine_abs(θ:Fin 4→ℝ)(δ:Fin (m+1)→ℝ)
    {lo hi σ:ℝ}(s0:0<σ)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualUniformPairedAngleChamber θ lo hi σ)(i j:Fin (m+1))(a:Fin 4):
    σ≤|Real.sin (actualPairedLetterAngle θ δ i j a)|:=by
  have C:=actual_paired_mean_angle_interval δ D i j
  have P:=H _ C.1 C.2
  fin_cases a
  · change σ≤|Real.sin (actualPairedMeanAngle δ i j-θ 0)|
    rw [abs_of_nonpos (by linarith [P.1] : Real.sin (actualPairedMeanAngle δ i j-θ 0)≤0)]
    linarith [P.1]
  · change σ≤|Real.sin (actualPairedMeanAngle δ i j-θ 1)|
    rw [abs_of_nonpos (by linarith [P.2.1] : Real.sin (actualPairedMeanAngle δ i j-θ 1)≤0)]
    linarith [P.2.1]
  · exact P.2.2.1.trans (le_abs_self _)
  · exact P.2.2.2.trans (le_abs_self _)

theorem actual_paired_profile_divisor_bound(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ:ℝ}(s0:0<σ)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualUniformPairedAngleChamber θ lo hi σ)(i j:Fin (m+1))(a:Fin 4):
    σ*actualCandidateRadialModulus (actualPairedTrialLog x δ) i j≤
      ‖1-normalizedLetter (actualPhysicalAngleFugacity θ)
        (actualLogChartRatio (actualPairedTrialLog x δ) (.inl i) (.inr j)) a‖:=by
  let l:=actualPairedTrialLog x δ
  let Y:=actualPhysicalAngleFugacity θ
  let r:=actualExpCartanLogPoint l (.inr j)/actualExpCartanLogPoint l (.inl i)
  have RE:actualLogChartRatio l (.inl i) (.inr j)=r:=actual_log_chart_ratio_eq _ _ _
  have E:0<Real.exp (x j-x i):=Real.exp_pos _
  have N:actualCandidateRadialModulus l i j=Real.exp (x j-x i):=by
    rw [actualCandidateRadialModulus,RE]
    exact actual_paired_trial_ratio_norm x δ i j
  have I:(normalizedLetter Y r a).im=Real.exp (x j-x i)*Real.sin (actualPairedLetterAngle θ δ i j a):=
    actual_paired_trial_letter_im x δ θ i j a
  rw [show actualPairedTrialLog x δ=l from rfl,N,RE]
  calc
    _≤Real.exp (x j-x i)*|Real.sin (actualPairedLetterAngle θ δ i j a)|:=by
      rw [mul_comm σ]
      exact mul_le_mul_of_nonneg_left (actual_uniform_letter_sine_abs θ δ s0 D H i j a) E.le
    _=|(normalizedLetter Y r a).im|:=by rw [I,abs_mul,abs_of_pos E]
    _=|(1-normalizedLetter Y r a).im|:=by simp [Complex.sub_im]
    _≤_:=Complex.abs_im_le_norm _

theorem actual_paired_profile_compact_clearance(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ d:ℝ}(s0:0<σ)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualUniformPairedAngleChamber θ lo hi σ)(dS:d≤σ/2):
    actualCompactRadialClearance (actualPhysicalAngleFugacity θ) (actualPairedTrialLog x δ) d:=by
  intro i j L U a
  refine dS.trans ((?_ : σ/2≤σ*actualCandidateRadialModulus (actualPairedTrialLog x δ) i j).trans
    (actual_paired_profile_divisor_bound x δ θ s0 D H i j a))
  have M:=mul_le_mul_of_nonneg_left L.le s0.le
  linarith

theorem actual_paired_trial_log_real(x δ:Fin (m+1)→ℝ)(i:Fin (m+1)):
    (actualPairedTrialLog x δ (.inl i)).re=x i∧(actualPairedTrialLog x δ (.inr i)).re=x i:=by
  constructor <;>simp [actualPairedTrialLog,Complex.sub_re,Complex.add_re,Complex.div_re,Complex.mul_re,Complex.mul_im,
    Complex.normSq_apply]

theorem actual_paired_mesh_radial_spacing(x δ:Fin (m+1)→ℝ){s:ℝ}
    (S:∀i j,i≠j→s≤|x i-x j|):
    (∀i j:Fin (m+1),i≠j→s≤|(actualPairedTrialLog x δ (.inl i)).re-(actualPairedTrialLog x δ (.inl j)).re|)∧
    (∀i j:Fin (m+1),i≠j→s≤|(actualPairedTrialLog x δ (.inr i)).re-(actualPairedTrialLog x δ (.inr j)).re|):=by
  constructor
  · intro i j ne
    rw [(actual_paired_trial_log_real x δ i).1,(actual_paired_trial_log_real x δ j).1]
    exact S i j ne
  · intro i j ne
    rw [(actual_paired_trial_log_real x δ i).2,(actual_paired_trial_log_real x δ j).2]
    exact S i j ne

def actualPairedMeshStaircaseMargin(L σ:ℝ):ℝ:=Real.exp (-L)*σ/(1+Real.exp L)^2
def actualPairedMeshShellCount(s:ℝ):ℝ:=2*(1+1/s)

theorem actual_paired_mesh_candidate(hk:0<k)
    (x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ L s h d ε:ℝ}
    (σ0:0<σ)(L0:0≤L)(s0:0<s)(s1:s≤1)
    (h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(ε0:0≤ε)(ε1:ε<1)
    (D:∀i,lo≤δ i∧δ i≤hi)(Ch:actualUniformPairedAngleChamber θ lo hi σ)
    (S:∀i j,i≠j→s≤|x i-x j|)(A:∀i:Fin m,|x i.succ-x i.castSucc|≤L)
    (ChClear:d+8*h≤σ/2)(WClear:8*h<s)
    (E:‖actualLogMultiplicativeResidual k τ (actualPhysicalAngleFugacity θ) (actualPairedTrialLog x δ)‖≤ε)
    (G:h*((k:ℝ)+2*actualShellSlopeSumBudget (actualPairedMeshShellCount s) d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualQuadraticStaircaseResidualConstant (m+1) k (actualPairedMeshStaircaseMargin L σ)
       (actualShellSlopeSumBudget (actualPairedMeshShellCount s) d) ε*
       (2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget (actualPairedMeshShellCount s) d)^2+
       2*(1+ε)*actualShellChangeSumBudget (actualPairedMeshShellCount s) h d)≤(c:ℝ))
    (R:actualQuadraticStaircaseResidualConstant (m+1) k (actualPairedMeshStaircaseMargin L σ)
       (actualShellSlopeSumBudget (actualPairedMeshShellCount s) d) ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall (actualPairedTrialLog x δ) h,
      ActiveOriginalVacuum k τ (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint y)∧
      ‖y-actualPairedTrialLog x δ‖≤
        actualQuadraticStaircaseResidualConstant (m+1) k (actualPairedMeshStaircaseMargin L σ)
          (actualShellSlopeSumBudget (actualPairedMeshShellCount s) d) ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall (actualPairedTrialLog x δ) h,
        solutions k τ (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint z))
          (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  let l:=actualPairedTrialLog x δ
  let Y:=actualPhysicalAngleFugacity θ
  have U:∀a,‖Y a‖=1:=actual_angle_fugacity_unit θ
  have ny:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  have P:actualCompactRadialClearance Y l (d+8*h):=actual_paired_profile_compact_clearance x δ θ σ0 D Ch ChClear
  obtain ⟨XL,XU⟩:=actual_paired_mesh_radial_spacing x δ S
  have W:actualLogWeylCenterMargin l h:=actual_weyl_center_margin_from_radial_spacing l h0 s0 s1 WClear XL XU
  have Count:actualRadialRowShellPopulationBound l (actualPairedMeshShellCount s):=
    actual_radial_shell_population_from_spacing l s0 XL XU
  have M:actualStaircaseMargin Y (actualExpCartanLogPoint l) (actualPairedMeshStaircaseMargin L σ):=
    actual_compact_links_staircase Y _ U σ0 (Real.exp_pos _) (Real.exp_pos _).le
      (actual_paired_profile_compact_links x δ θ σ0 L0 D (actual_uniform_chamber_strict θ σ0 Ch) A)
  exact actual_quadratic_shell_candidate hk U ny l h0 h16 d0 d38
    (by unfold actualPairedMeshStaircaseMargin;positivity) ε0 ε1
    (by unfold actualPairedMeshShellCount;positivity) P W Count M E G c1 Q R

#print axioms actual_paired_profile_compact_clearance
#print axioms actual_paired_mesh_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
