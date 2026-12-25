import AdS4CFT3.ThermalHairLevelEquilibria
import AdS4CFT3.ThermalHairStationTangent

/-!
# Physical mixed boundary compared with the transverse zero-mode Robin value

On the original nonlinear fixed-κ branch, the physical horizon itself
varies with the background amplitude. Holding it fixed *within* each
transverse perturbation removes a spurious contribution proportional
to the shape overlap. The sharp leading gap is 2(gI₄+γIgrav)a² even
when the background shape coordinate does not vanish at the origin.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qLevelProfile (g γ b : ℝ) (x : QControl) := (qFreeState g γ b x).1

def qLevelTangentProfile (g γ a : ℝ) := deriv (qStationZ (qLevelY g γ a)) a

def qLevelTrace (μ g γ a : ℝ) : QBFTrace :=
  ⟨qBFAlpha (qTR g γ a) 1,qBFBeta (qTR g γ a) μ 1 (qLevelTangentProfile g γ a)⟩

def qLevelRobin (μ g γ a : ℝ) := (qLevelTrace μ g γ a).response/(qLevelTrace μ g γ a).source

lemma qLevelProfile_C1 (g γ b : ℝ) : ContDiffAt ℝ 1 (qLevelProfile g γ b) (0,b) :=
  contDiffAt_fst.comp _ (qFreeState_C1 g γ b)

lemma qLevelProfile_jet (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, HasDerivAt (qStationZ (qLevelY g γ a))
      (a^2 • qLevelJetCoeff (qLevelProfile g γ (qFixBase g γ)) (qFixedX g γ (a^2))) a := by
  have T := (qFixedControls_tendsto g γ).eventually ((qLevelProfile_C1 g γ _).eventually (by decide))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds T,self_mem_nhdsWithin] with a J N
  exact qLevel_weighted_jet (show a≠0 from N) (J.differentiableAt one_ne_zero)

lemma qLevelTangentProfile_small (g γ : ℝ) :
    Tendsto (qLevelTangentProfile g γ) (𝓝[≠]0) (𝓝 0) := by
  let f := qLevelProfile g γ (qFixBase g γ)
  have Q := (qLevelJetCoeff_cont (qLevelProfile_C1 g γ (qFixBase g γ))).tendsto.comp (qFixedControls_tendsto g γ)
  have C : Tendsto (fun a : ℝ => a^2 • qLevelJetCoeff f (qFixedX g γ (a^2))) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul,Function.comp_def] using qSquare_at_zero.smul Q
  exact (C.mono_left nhdsWithin_le_nhds).congr' ((qLevelProfile_jet g γ).mono fun a J => J.deriv.symm)

lemma qLevelTangentProfile_read (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qReadZ (qLevelTangentProfile g γ a)=a^2*
      qLevelJetCoeff (qFreeP g γ (qFixBase g γ)) (qFixedX g γ (a^2)) := by
  have T := (qFixedControls_tendsto g γ).eventually ((qFreeP_C1_center g γ _).eventually (by decide))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds T,self_mem_nhdsWithin,qLevelProfile_jet g γ] with a Q N J
  let b := qFixBase g γ
  let c := qTC g γ a
  have D := qLevel_weighted_jet (show a≠0 from N) (Q.differentiableAt one_ne_zero)
  have V := qReadZ.hasFDerivAt.comp_hasDerivAt a J.differentiableAt.hasDerivAt
  have E : (fun t => qReadZ (qStationZ (qLevelY g γ a) t))=ᶠ[𝓝 a]
      (fun t => t^3 • qFreeP g γ b (qLevelControl a c t)) := by
    apply Eventually.of_forall; intro t
    change qReadZ (t^3 • (qLevelY g γ a t).1)=t^3 • qFreeP g γ b (qLevelControl a c t)
    rw [map_smul]; rfl
  exact V.unique (D.congr_of_eventuallyEq E)

/-- The compact source-one perturbation carries physical source
R^(3/2). Dividing its response by that source removes the apparent
overall radius weight but retains the physical logarithmic shift. -/
lemma qBFRobin_unit {R μ : ℝ} (A : 0<R) (U : 0<μ) (z : QProfile) :
    qBFBeta R μ 1 z / qBFAlpha R 1=qCritical μ-Real.log R+qReadZ z := by
  have W := Real.rpow_pos_of_pos A (3/2:ℝ)
  have e : qEvaluate (qPSolve z) 0=qReadZ z := qEvaluate_apply _ qUZero
  unfold qBFBeta qBFAlpha qHairP qCritical
  rw [Real.log_div A.ne' U.ne',e]; field_simp [W.ne']; ring

/-- Exact split in the *physical* Robin couplings, not a response
expansion at fixed c. -/
theorem fixed_boundary_transverse_gap {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qCritical μ-qLevelRobin μ g γ a=
      a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2)) := by
  filter_upwards [qLevelTangentProfile_read g γ] with a K
  change qCritical μ-qBFBeta (qTR g γ a) μ 1 (qLevelTangentProfile g γ a)/qBFAlpha (qTR g γ a) 1=_
  rw [qBFRobin_unit (R:=qTR g γ a) (Real.exp_pos _) U,K]
  have L : Real.log (qTR g γ a)=a^2*qFreeP g γ (qFixBase g γ) (qFixedX g γ (a^2)) := Real.log_exp _
  rw [L]; unfold qLevelGapCoeff qLevelJetCoeff; simp only [smul_eq_mul]; ring

theorem fixed_boundary_transverse_scaled_gap {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    Tendsto (fun a => (qCritical μ-qLevelRobin μ g γ a)/a^2) (𝓝[≠]0) (𝓝 (2*qBareFourth g γ)) := by
  apply ((fixed_boundary_level_gap_limit g γ).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [fixed_boundary_transverse_gap U g γ,self_mem_nhdsWithin] with a E N
  rw [E]; field_simp [show a≠0 from N]

theorem fixed_boundary_above_transverse {μ g γ : ℝ} (U : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qLevelRobin μ g γ a<qCritical μ := by
  have B : 0<qBareFourth g γ := add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le)
    (mul_pos Y qGravityOverlap_pos)
  have T := (fixed_boundary_transverse_scaled_gap U g γ).eventually (Ioi_mem_nhds (show 0<2*qBareFourth g γ by positivity))
  filter_upwards [T,self_mem_nhdsWithin] with a h N
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_ne_zero (show a≠0 from N))).mp h)

/-- Nodelessness on the infinite exterior and at the moving horizon
is proved uniformly in the background amplitude after the control
velocity has been desingularized. -/
theorem thermal_transverse_nodeless (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ r, qTR g γ a≤r →
      0<qPDot (qStationV (qTR g γ a) (qLevelY g γ a)) a r := by
  have K := (qTangentGreen.continuous.continuousAt.tendsto.comp (qLevelTangentProfile_small g γ)).norm
  have N := K.eventually (Iio_mem_nhds (show ‖qTangentGreen 0‖<1 by simp))
  filter_upwards [N,qLevelProfile_jet g γ] with a B J
  exact qStation_tangent_positive (Real.exp_pos _) J.differentiableAt B

#print axioms fixed_boundary_transverse_gap
#print axioms fixed_boundary_transverse_scaled_gap
#print axioms thermal_transverse_nodeless
end
end AdS4CFT3.Scalar.Thermal
