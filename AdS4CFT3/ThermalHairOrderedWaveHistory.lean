import AdS4CFT3.ThermalHairCharacteristicRegularity
import AdS4CFT3.ThermalHairOrderedNullEnergy

/-!
# From original time-dependent Einstein constraints to nonmodal stability

A solution is specified in the physical metric equations in static areal
coordinates; its scalar is smooth when viewed in the advanced chart.
The field and its velocity, the Schwarzschild-radial momentum transform,
interior slab regularity, and neutral charge on every slice are deduced.
Only the BF/ingoing endpoint regularity and the initial energy remain
as boundary hypotheses. Thus the estimate on the physical branch is
not merely a statement conditional on a separately postulated master PDE.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qOrderedOpticalClock (g γ a : ℝ) := qArealTortoise (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a)

def QOrderedPhysicalHistory (g γ a : ℝ) (m z vel acc : ℝ→ℝ→ℝ) (h : QBFArealChart→ℝ) :=
  let φ:=qThermalHessianPhi g γ a
  QLorentzHistory (qTR g γ a) γ (qThermalHessianD g γ a) (qThermalHessianF g γ a) φ
    (fun r=>qPotentialD g (φ r)) (fun r=>qBFQuarticCurvature g (φ r))
    m z (qCharLift (qOrderedOpticalClock g γ a) h) vel acc

def qOrderedHistoryCharge (g γ a : ℝ) (m : ℝ→ℝ→ℝ) (h : QBFArealChart→ℝ) :=
  qLorentzCharge γ (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianPhi g γ a) m
    (qCharLift (qOrderedOpticalClock g γ a) h)

theorem actual_ordered_principal_diff (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,∀ r,qTR g γ a<r →
      DifferentiableAt ℝ (qBFJacobiPrincipal (qThermalHessianD g γ a) (qThermalHessianF g γ a)) r := by
  filter_upwards [qThermal_path g γ] with a path
  intro r p
  have field:=path.2.self_of_nhds
  have d:=(qAreal_jacobi_background field).lapse _ p
  have f:=qMetricF_jet field p
  exact (d.differentiableAt.fun_mul (differentiableAt_id.pow 2)).fun_mul f.differentiableAt

theorem actual_ordered_history_evolution {μ γ : ℝ} (M : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {t0 t1 ti ri : ℝ} {m z vel acc : ℝ→ℝ→ℝ} {h : QBFArealChart→ℝ} {α β dα dβ d p : ℝ→ℝ},
      (∀ v r,qTR g γ a<r → ContDiffAt ℝ 2 h (v,r)) → QOrderedPhysicalHistory g γ a m z vel acc h →
      qTR g γ a<ri → qOrderedHistoryCharge g γ a m h ti ri=0 →
      QCharTraceWindow (qTR g γ a) μ t0 t1 (qBFFamilySlice h) (qBFParamPartial h) α β dα dβ d p →
      QCharUniformData (qTR g γ a) μ t0 t1 (qBFFamilySlice h) (qBFParamPartial h) α dα →
      QOrderedNullEvolution μ g γ a t0 t1 (qBFFamilySlice h) (qBFParamPartial h) α β dα dβ d p := by
  filter_upwards [actual_thermal_jacobi_reference M Y g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_principal_diff g γ),
    eventually_nhdsWithin_of_eventually_nhds (qThermal_path g γ)] with a A N P path
  intro t0 t1 ti ri m z vel acc h α β dα dβ d p c history exterior neutral traces uniform
  have Q:=qChar_coupled_to_wave (qAreal_jacobi_background path.2.self_of_nhds) N c P history exterior neutral
  exact ⟨Q,qChar_slab_from_C2 c P A.potentialCont,traces,qChar_bounds_of_data A N uniform⟩

lemma qChar_trial_from_ingress {R μ : ℝ} {h : QBFArealChart→ℝ} {v a b : ℝ}
    (C : ∀ t r,R<r → ContDiffAt ℝ 2 h (t,r)) (IR : ∃ δ,Tendsto (qBFFamilySlice h v) (𝓝[>]R) (𝓝 δ))
    (UV : QBFScalarTraceAt μ (qBFFamilySlice h v) ⟨a,b⟩) :
    QBFQuadraticTrial R μ (qBFFamilySlice h v) a b :=
  ⟨fun _ p=>(qChar_slice_r_reg p C).1,fun _ p=>(qChar_slice_r_reg p C).2.continuousAt.continuousWithinAt,IR,UV.response⟩

theorem actual_ordered_physical_nonmodal_stability {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {t0 t1 ti ri E0 : ℝ} {m z vel acc : ℝ→ℝ→ℝ} {h : QBFArealChart→ℝ} {α β dα dβ d p : ℝ→ℝ},
      (∀ v r,qTR g γ a<r → ContDiffAt ℝ 2 h (v,r)) → QOrderedPhysicalHistory g γ a m z vel acc h →
      qTR g γ a<ri → qOrderedHistoryCharge g γ a m h ti ri=0 → t0<t1 →
      QCharTraceWindow (qTR g γ a) μ t0 t1 (qBFFamilySlice h) (qBFParamPartial h) α β dα dβ d p →
      QCharUniformData (qTR g γ a) μ t0 t1 (qBFFamilySlice h) (qBFParamPartial h) α dα →
      (∃ h1,Tendsto (qBFFamilySlice h t1) (𝓝[>](qTR g γ a)) (𝓝 h1)) → (∀ t∈Icc t0 t1,β t=qCritical μ*α t) →
      Tendsto (qOrderedSliceEnergy μ g γ a (qBFFamilySlice h) α t0) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 E0) →
      ∃ E1 : ℝ,Tendsto (qOrderedSliceEnergy μ g γ a (qBFFamilySlice h) α t1) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 E1) ∧
        0≤E1 ∧ E1≤E0 ∧ E1+qCharHeatLoss (qTR g γ a) t0 t1 d=E0 ∧
          a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2))*(α t1)^2/2≤E1 := by
  filter_upwards [actual_ordered_history_evolution M Y.ne' g,actual_ordered_characteristic_energy M G Y] with a Q budget
  intro t0 t1 ti ri E0 m z vel acc h α β dα dβ d p smooth wave rad neutral tm trace uniform horizon robin init
  have evo:=Q smooth wave rad neutral trace uniform
  have trial:=qChar_trial_from_ingress smooth horizon (trace.fieldUV t1 ⟨tm,le_rfl⟩)
  exact budget.closed evo tm.le init trial robin

#print axioms actual_ordered_physical_nonmodal_stability
end
end AdS4CFT3.Scalar.Thermal
