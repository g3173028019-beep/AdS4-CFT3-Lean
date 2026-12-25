import AdS4CFT3.ThermalHairOrderedModeStability

/-!
# Optical theorem on the original backreacting ordered family

At s=0 the dynamical homogeneous coupled current is exactly conserved.
Its two independent endpoints are the real/imaginary BF data and the
future-horizon amplitude measured in advanced time. The nontrivial
scalar backreaction in U cancels from the conserved current; it does
not cancel from the field that determines its horizon amplitude.
Consequently the area coefficient is the real moving area qTR², not
the vacuum value one. No spectral or QFT input beyond the stated
assignment of source and response is required.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem qAreal_scattering_flux_match {R μ ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}
    (A : QArealOpticalEnd R D F) (T : QBFStabilityReference R μ D F U f z)
    (Q : QArealWavePair R 0 ω D F U u v) (I : QArealIngoingPair R 0 ω D F u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    x.pair y=R^2*ω*(a^2+b^2) := by
  have G (r : ℝ) (p : R<r):HasDerivAt (qBFPhysicalPairFlux D F u v) 0 r:=by simpa using qAreal_current_jet Q p
  obtain ⟨j,B⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ p=>(G _ p).differentiableAt.differentiableWithinAt) (fun _ p=>(G _ p).deriv)
  have Z:Tendsto (qOptEnvelope R 0 D F) (𝓝[>]R) (𝓝 1):=by change Tendsto (fun r=>Real.exp (0*_)) _ _; simp
  have L:=qOpt_current_tip A I Z
  have H:=qAreal_current_adS T X Y
  have l:Tendsto (qBFPhysicalPairFlux D F u v) (𝓝[>]R) (𝓝 j):=by
    apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin] with r p using (B r p).symm
  have h:Tendsto (qBFPhysicalPairFlux D F u v) atTop (𝓝 j):=by
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop R] with r p using (B r p).symm
  simpa [mul_assoc] using (tendsto_nhds_unique H h).trans (tendsto_nhds_unique l L)

theorem actual_ordered_horizon_optical_identity {μ g γ : ℝ} (M : 0<μ) (Y : γ≠0) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ω ah bh : ℝ} {mx my zx zy u v : ℝ→ℝ} {x y : QBFTrace},
      ω≠0 → QOrderedLorentzMode g γ a 0 ω mx my zx zy u v →
      QArealIngoingPair (qTR g γ a) 0 ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) u v ah bh →
      QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y →
      x.pair y=(qTR g γ a)^2*ω*(ah^2+bh^2) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_wave_master (g:=g) (γ:=γ)),
    actual_thermal_jacobi_reference M Y g] with a optical master ref
  intro ω ah bh mx my zx zy u v x y O Q I X Z
  exact qAreal_scattering_flux_match optical ref (master (by simpa using pow_ne_zero 2 O) Q) I X Z

/-- As a local observable the imaginary inverse response is independent
of any *real* double-trace contact term. Its real part shifts by that
same contact coupling, exactly where the source norm is nonzero. -/
theorem qAreal_double_trace_frequency_shift (κ η : ℝ) (x y : QBFTrace) (S : qBFSourceSquare x y≠0) :
    qMixedInverseReal (κ+η) x y=qMixedInverseReal κ x y+η ∧
    qMixedInverseImag (κ+η) x y=qMixedInverseImag κ x y := by
  constructor
  · unfold qMixedInverseReal; field_simp [S]
    unfold qMixedDrive qBFSourceSquare; ring
  · rw [qMixedInverseImag_pair,qMixedInverseImag_pair]

/-- Simultaneous finite BF scale change and Robin transport leaves both
quadratures of χ and its inverse invariant, even with logarithmic
mixing. No division cancellation with a potentially zero source. -/
theorem qAreal_dynamic_BF_scheme (κ η : ℝ) (x y : QBFTrace) :
    qMixedSusceptReal (κ+η) (x.shift η) (y.shift η)=qMixedSusceptReal κ x y ∧
    qMixedSusceptImag (κ+η) (x.shift η) (y.shift η)=qMixedSusceptImag κ x y ∧
    qMixedInverseReal (κ+η) (x.shift η) (y.shift η)=qMixedInverseReal κ x y ∧
    qMixedInverseImag (κ+η) (x.shift η) (y.shift η)=qMixedInverseImag κ x y := by
  have J (v : QBFTrace):qMixedDrive (κ+η) (v.shift η)=qMixedDrive κ v:=by unfold qMixedDrive QBFTrace.shift; dsimp; ring
  unfold qMixedSusceptReal qMixedSusceptImag qMixedInverseReal qMixedInverseImag qMixedDriveSquare qBFSourceSquare
  rw [J,J]; exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms actual_ordered_horizon_optical_identity
end
end AdS4CFT3.Scalar.Thermal
