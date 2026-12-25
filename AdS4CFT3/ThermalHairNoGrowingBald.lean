import AdS4CFT3.ThermalHairLorentzianKG

/-!
# No real exponentially growing separated bald scalar mode at the threshold

This is a statement about the Lorentzian initial-value equation on the
actual black hole. A smooth ingoing horizon profile and the strong BF
trace are the boundary conditions. We do not assume square integrability
of an unrenormalized energy or of the field in a weight chosen to force
the eigenvalue sign. The result includes the marginal *static* saddle;
it does not equate absence of growing modes with a semigroup decay bound.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem qSchwLaplace_trial {R μ lam s : ℝ} {u : ℝ→ℝ} {v : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (S : 0<s) (G : QSchwLaplaceMode R lam s u)
    (I : QSchwIngoingReal R s u) (T : QBFScalarTraceAt μ u v) : QBFQuadraticTrial R μ u v.source v.response :=
  ⟨G.scalar,qSchwLoaded_deriv_cont P N G,⟨0,(qSchwIngoingReal_horizon P N S I).1⟩,T.response⟩

theorem qSchwLaplace_no_growth {R μ κ lam s : ℝ} {u : ℝ→ℝ} {v : QBFTrace}
    (P : 0<R) (N : 1<3*R^2)
    (A : QBFStabilityReference R μ (fun _=>1) (qSchwF R) qSchwPotential (qSchwMode R) (qSchwTrace R μ))
    (K : qRadiusRobin μ R≤κ) (L : 0≤lam) (S : 0<s)
    (G : QSchwLaplaceMode R lam s u) (I : QSchwIngoingReal R s u)
    (T : QBFScalarTraceAt μ u v) (B : v.response=κ*v.source) : ∀ r, R<r → u r=0 := by
  have H:=bf_no_mode_of_positive_shift (κ:=κ) A (qSchwLaplace_trial P N S G I T) T
    (qSchwLaplaceShift_cont lam s P N) (fun _ p=>qSchwLaplaceShift_pos P N L S.ne' p) G
    (qSchwIngoingReal_selfFlux P N S I)
  rw [qSchwTrace_ratio P] at H
  exact H K B

def QSchwNoRealGrowth (R μ κ : ℝ) : Prop :=
  ∀ {lam s : ℝ} {u : ℝ→ℝ} {v : QBFTrace}, 0≤lam → 0<s → QSchwLaplaceMode R lam s u →
    QSchwIngoingReal R s u → QBFScalarTraceAt μ u v → v.response=κ*v.source → ∀ r, R<r → u r=0

/-- Vary the *actual* bald horizon radius/temperature; every nonnegative
angular eigenvalue is allowed, including the homogeneous mode. -/
theorem actual_bald_no_real_growing_mode {μ : ℝ} (M : 0<μ) :
    ∀ᶠ τ : ℝ in 𝓝 2, ∀ {κ}, qCriticalThermal μ τ≤κ → QSchwNoRealGrowth (qVacR τ) μ κ := by
  filter_upwards [qSchw_vacuum_controls,actual_vacuum_thermal_reference M] with τ h a
  intro κ K lam s u v l g E I T B
  exact qSchwLaplace_no_growth (qVacR_positive τ) h.1 a K l g E I T B

theorem actual_critical_no_real_growing_mode {μ : ℝ} (M : 0<μ) :
    QSchwNoRealGrowth 1 μ (qCritical μ) := by
  have H:=(actual_bald_no_real_growing_mode M).self_of_nhds (κ:=qCritical μ)
  rw [qCriticalThermal_two,qVacR_two] at H
  intro lam s u v L S G I T B; exact H le_rfl L S G I T B

theorem actual_hot_no_real_growing_mode {μ : ℝ} (M : 0<μ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, QSchwNoRealGrowth (qVacR (2+d)) μ (qCritical μ) := by
  have V:Tendsto (fun d : ℝ=>2+d) (𝓝[>]0) (𝓝 2):=by simpa using (qTemperature_detune (σ:=1))
  filter_upwards [V.eventually (actual_bald_no_real_growing_mode M),qBald_above_threshold (μ:=μ)] with d a k
  exact a k.le

/-- Along the open positive Laplace axis χ(s)=α/j is positive whenever
a driven nontrivial solution exists. No existence/meromorphy hypothesis
has been smuggled into a positive action. -/
theorem actual_bald_laplace_susceptibility_positive {μ : ℝ} (M : 0<μ) :
    ∀ᶠ τ : ℝ in 𝓝 2, ∀ {κ lam s : ℝ} {u : ℝ→ℝ} {v : QBFTrace},
      qCriticalThermal μ τ≤κ → 0≤lam → 0<s → QSchwLaplaceMode (qVacR τ) lam s u →
      QSchwIngoingReal (qVacR τ) s u → QBFScalarTraceAt μ u v →
      (∃ r, qVacR τ<r ∧ u r≠0) → 0<v.source/(κ*v.source-v.response) := by
  filter_upwards [qSchw_vacuum_controls,actual_vacuum_thermal_reference M] with τ h a
  intro κ lam s u v k l g E I T nz
  have P:=qVacR_positive τ
  have K:(qSchwTrace (qVacR τ) μ).response/(qSchwTrace (qVacR τ) μ).source≤κ:=by
    rw [qSchwTrace_ratio P]; exact k
  have J:=bf_shifted_drive_positive a (qSchwLaplace_trial P h.1 g E I T) T
    (qSchwLaplaceShift_cont lam s P h.1) (fun _ p=>qSchwLaplaceShift_pos P h.1 l g.ne' p) E
    (qSchwIngoingReal_selfFlux P h.1 g I) K nz
  exact (div_pos_iff.mpr (mul_pos_iff.mp J))

#print axioms actual_bald_no_real_growing_mode
#print axioms actual_bald_laplace_susceptibility_positive
end
end AdS4CFT3.Scalar.Thermal
