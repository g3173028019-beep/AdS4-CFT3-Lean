import AdS4CFT3.ThermalHairCoupledLaplaceTest

/-!
# No growing homogeneous Einstein–scalar mode on either ordered saddle

This theorem uses C42's original, nonperturbative, variable-radius
ordered backgrounds and the measured fixed-areal neutral slope. The
master potential includes its gravitational term. For every nonzero
small hair amplitude and every positive growth rate, the scalar and
mass perturbations vanish; in the boundary-fixed time gauge so do both
lapse quadratures. Angular metric harmonics, decay estimates and
nonlinear stability are outside the statement.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qLorentz_scalar_zero_deriv {R r : ℝ} {u : ℝ→ℝ} (p : R<r) (Z : ∀ x,R<x → u x=0) : deriv u r=0 :=
  ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq (qSchwExterior_germ p Z)).deriv

lemma qLorentz_lapse_gauge {R γ : ℝ} {φ u z : ℝ→ℝ} (U : ∀ r,R<r → u r=0)
    (L : ∀ r,R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ u r) r) :
    ∃ c,∀ r,R<r → z r=c := by
  have H (r : ℝ) (p : R<r) : HasDerivAt z 0 r:=by
    simpa [qBFJacobiLapseLoad,qLorentz_scalar_zero_deriv p U] using L r p
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ p=>(H _ p).differentiableAt.differentiableWithinAt) (fun _ p=>(H _ p).deriv)

lemma qLorentz_lapse_gauge_fixed {R γ : ℝ} {φ u z : ℝ→ℝ} (U : ∀ r,R<r → u r=0)
    (L : ∀ r,R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ u r) r)
    (T : Tendsto z atTop (𝓝 0)) : ∀ r,R<r → z r=0 := by
  obtain ⟨c,H⟩:=qLorentz_lapse_gauge U L
  have J:Tendsto z atTop (𝓝 c):=tendsto_const_nhds.congr' ((eventually_gt_atTop R).mono fun r p=>(H r p).symm)
  rw [tendsto_nhds_unique J T] at H
  exact H

def QOrderedLorentzMode (g γ a s ω : ℝ) (mx my zx zy u v : ℝ→ℝ) : Prop :=
  let φ:=qThermalHessianPhi g γ a
  QLorentzCoupledPair (qTR g γ a) γ s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) φ
    (fun r=>qPotentialD g (φ r)) (fun r=>qBFQuarticCurvature g (φ r)) mx my zx zy u v

theorem actual_ordered_wave_master {g γ : ℝ} :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ {s ω : ℝ} {mx my zx zy u v : ℝ→ℝ}, s^2+ω^2≠0 →
      QOrderedLorentzMode g γ a s ω mx my zx zy u v →
      QArealWavePair (qTR g γ a) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a)
        (qThermalHessianU g γ a) u v := by
  filter_upwards [qThermal_path g γ] with a h
  intro s ω mx my zx zy u v n Q
  have G:=qAreal_jacobi_background h.2.self_of_nhds
  exact QLorentzCoupledPair.master G Q n

/-- The spectral statement includes the metric fields; it is not a
probe KG theorem on a stationary metric with the lapse ignored. -/
theorem actual_ordered_no_growing_einstein_scalar {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {s ω ah bh : ℝ} {mx my zx zy u v : ℝ→ℝ} {x y : QBFTrace},
      0<s → QOrderedLorentzMode g γ a s ω mx my zx zy u v →
      QArealIngoingPair (qTR g γ a) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) u v ah bh →
      QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y →
      x.response=qCritical μ*x.source → y.response=qCritical μ*y.source →
      Tendsto zx atTop (𝓝 0) → Tendsto zy atTop (𝓝 0) →
      ∀ r,qTR g γ a<r → u r=0 ∧ v r=0 ∧ mx r=0 ∧ my r=0 ∧ zx r=0 ∧ zy r=0 := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_wave_master (g:=g) (γ:=γ)),
    actual_thermal_jacobi_reference M Y.ne' g,fixed_boundary_above_transverse M G Y] with a optical master ref K
  intro s ω ah bh mx my zx zy u v x y S Q I X Z BX BY Gx Gy
  have n:s^2+ω^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos S) (sq_nonneg ω)).ne'
  have B:=qAreal_homogeneous_growth_excluded optical ref K.le S (master n Q) I X Z BX BY
  have Lx:=qLorentz_lapse_gauge_fixed (fun r p=>(B r p).1) Q.x.lapse Gx
  have Ly:=qLorentz_lapse_gauge_fixed (fun r p=>(B r p).2) Q.y.lapse Gy
  intro r p
  obtain ⟨x,y⟩:=B r p
  obtain ⟨m,l⟩:=Q.mass_reduced n p
  exact ⟨x,y,by simpa only [x,mul_zero] using m,by simpa only [y,mul_zero] using l,Lx r p,Ly r p⟩

#print axioms actual_ordered_wave_master
#print axioms actual_ordered_no_growing_einstein_scalar
end
end AdS4CFT3.Scalar.Thermal
