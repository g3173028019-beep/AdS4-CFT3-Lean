import AdS4CFT3.ThermalHairFrequencyCurrent

/-!
# Mode stability of the BF scalar in the actual nonextremal bald geometry

For a real mixed boundary coupling a complex unstable frequency cannot
have nonzero imaginary part in *any* nonextremal member of the
hyperbolic Schwarzschild family. The KG flux forces a nonzero optical
norm if it does. The remaining possible pure growth is then ruled out
by the nodeless reference solution on the stable side of its *actual*
Robin threshold. All angular eigenvalues λ≥0 are included; no restriction
on the size of |ω| or s>0. This does not prove decay of unseparated
data or exclude metric perturbations, branch cuts, or nonlinear dynamics.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qBFTrace_mixed_pair {x y : QBFTrace} {κ : ℝ} (X : x.response=κ*x.source) (Y : y.response=κ*y.source) :
    x.pair y=0 := by unfold QBFTrace.pair; rw [X,Y]; ring

/-- A conservative real Robin condition is sufficient for this
restriction even *below* the thermodynamic critical temperature. No
ground state, smallness hypothesis, or sign of the angular term here. -/
theorem bald_no_overstable_scalar {R μ κ lam s ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (S : 0<s) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam s ω u v) (I : QSchwIngoingPair R s ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.response=κ*x.source) (BY : y.response=κ*y.source) : ∀ r, R<r → u r=0 ∧ v r=0 :=
  (qSchw_frequency_norm_sign P N M S W Q I X Y).2 (qBFTrace_mixed_pair BX BY)

def QSchwNoGrowingPair (R μ κ : ℝ) : Prop :=
  ∀ {lam s ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}, 0≤lam → 0<s →
    QSchwFrequencyPair R lam s ω u v → QSchwIngoingPair R s ω u v a b →
    QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y →
    x.response=κ*x.source → y.response=κ*y.source → ∀ r, R<r → u r=0 ∧ v r=0

theorem qSchw_real_stability_implies_complex {R μ κ : ℝ}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (A : QSchwNoRealGrowth R μ κ) :
    QSchwNoGrowingPair R μ κ := by
  intro lam s ω a b u v x y L S Q I X Y BX BY r p
  by_cases O : ω=0
  · subst ω
    obtain ⟨qu,qv⟩:=qSchwFrequencyPair_real_axis Q
    obtain ⟨iu,iv⟩:=qEFStatic_real_axis I
    exact ⟨A L S qu iu X BX r p,A L S qv iv Y BY r p⟩
  · exact bald_no_overstable_scalar P N M S O Q I X Y BX BY r p

/-- In the exp(z t) convention the entire open Re(z)>0 half-plane
contains no nontrivial smooth ingoing, homogeneous mixed-boundary
separated scalar solution above the true local threshold κ*(τ). -/
theorem actual_bald_no_complex_growing_mode {μ : ℝ} (M : 0<μ) :
    ∀ᶠ τ : ℝ in 𝓝 2, ∀ {κ}, qCriticalThermal μ τ≤κ → QSchwNoGrowingPair (qVacR τ) μ κ := by
  filter_upwards [qSchw_vacuum_controls,actual_bald_no_real_growing_mode M] with τ h a
  intro κ K
  exact qSchw_real_stability_implies_complex (qVacR_positive τ) h.1 M (a K)

theorem actual_critical_no_complex_growing_mode {μ : ℝ} (M : 0<μ) : QSchwNoGrowingPair 1 μ (qCritical μ) :=
  qSchw_real_stability_implies_complex (by norm_num) (by norm_num) M (actual_critical_no_real_growing_mode M)

theorem actual_hot_no_complex_growing_mode {μ : ℝ} (M : 0<μ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, QSchwNoGrowingPair (qVacR (2+d)) μ (qCritical μ) := by
  have V:Tendsto (fun d : ℝ=>2+d) (𝓝[>]0) (𝓝 2):=by simpa using (qTemperature_detune (σ:=1))
  filter_upwards [V.eventually (actual_bald_no_complex_growing_mode M),qBald_above_threshold (μ:=μ)] with d a k
  exact a k.le

/-- The analogous Dirichlet zero-log branch has vanishing boundary
pairing even if its finite coefficients differ, so the off-axis
exclusion is not an artifact of dividing by a nonzero BF source. -/
theorem bald_no_overstable_zero_log {R μ lam s ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (S : 0<s) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam s ω u v) (I : QSchwIngoingPair R s ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.source=0) (BY : y.source=0) : ∀ r, R<r → u r=0 ∧ v r=0 :=
  (qSchw_frequency_norm_sign P N M S W Q I X Y).2 (by simp [QBFTrace.pair,BX,BY])

#print axioms bald_no_overstable_scalar
#print axioms actual_bald_no_complex_growing_mode
end
end AdS4CFT3.Scalar.Thermal
