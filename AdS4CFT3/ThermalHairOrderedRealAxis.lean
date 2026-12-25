import AdS4CFT3.ThermalHairLocalTransferRigidity

/-!
# No nonzero undamped homogeneous Einstein–scalar mode of the ordered saddle

The actual finite-hair Jacobi potential and actual optical speed have
one-sided limits for K=(DF)'/r+U/r². This bridges the nonperturbative
qTR/qTY background to the real-frequency transfer theorem. For a real
Robin datum, zero boundary symplectic flux implies zero horizon
amplitude; the separate horizon uniqueness theorem now kills the
whole coupled mode, including its metric in the fixed boundary clock.
The statement holds for *every real test κ*, independent of positivity
of the static Hessian. At ω=0 the argument is deliberately inapplicable.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem qAreal_hairy_transfer_regular {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R h v p M χ φ) :
    QWaveTransferRegular R (fun r=>Real.exp (-(χ r))) (qAF M) (qHairyU g γ M χ φ) := by
  let d:=fun r=>Real.exp (-(χ r))
  let k:=qWaveRWK d (qAF M) (qHairyU g γ M χ φ)
  have P (r : ℝ) (p : R<r) : k r=qHairySpeedSlope g γ M χ φ r/r+qHairyU g γ M χ φ r/r^2 := by
    unfold k qWaveRWK; rw [(qHairy_speed_slope_jet A p).deriv]
  have S:ContinuousOn (qHairySpeedSlope g γ M χ φ) (Ioi R):=by
    intro r p
    exact ((A.lapse r p).neg.exp.continuousAt.mul ((qMetricF_second A p).continuousAt.sub
      ((qMetricC_second A p).continuousAt.mul (qMetricF_jet A p).continuousAt))).continuousWithinAt
  have n (r : ℝ) (p : r∈Ioi R):r≠0:=(A.radius.trans p).ne'
  refine ⟨fun r p=>(qHairy_speed_slope_jet A p).differentiableAt,?_,?_⟩
  · apply ((S.div continuousOn_id n).add ((qAreal_jacobi_cont A).div (continuousOn_id.pow 2) (fun r p=>pow_ne_zero 2 (n r p)))).congr
    exact fun r p=>P r p
  · have V:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
    have J:=((qHairy_speed_slope_tip A T).div V A.radius.ne').add
      ((qHairy_effective_potential_tip A T).div (V.pow 2) (pow_ne_zero _ A.radius.ne'))
    exact ⟨_,J.congr' (by filter_upwards [self_mem_nhdsWithin] with r p using (P r p).symm)⟩

theorem actual_ordered_transfer_regular (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, QWaveTransferRegular (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a)
      (qThermalHessianU g γ a) := by
  filter_upwards [qThermal_path g γ] with a P
  have h:=P.1.radius
  apply qAreal_hairy_transfer_regular P.2.self_of_nhds
  exact ⟨qWPL_limitH (a:=id) γ (qTY g γ) h,qWPM_black_limitH (a:=id) (c:=qTC g γ) g γ (qTY g γ) h,
    qWPV_value_limitH (a:=id) (qTY g γ) h,qWPV_deriv_limitH (a:=id) (qTY g γ) h⟩

theorem actual_ordered_no_undamped_einstein_scalar {μ g γ : ℝ} (M : 0<μ) (Y : γ≠0) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {κ ω ah bh : ℝ} {mx my zx zy u v : ℝ→ℝ} {x y : QBFTrace},
      ω≠0 → QOrderedLorentzMode g γ a 0 ω mx my zx zy u v →
      QArealIngoingPair (qTR g γ a) 0 ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) u v ah bh →
      QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y → x.response=κ*x.source → y.response=κ*y.source →
      Tendsto zx atTop (𝓝 0) → Tendsto zy atTop (𝓝 0) →
      ∀ r,qTR g γ a<r → u r=0 ∧ v r=0 ∧ mx r=0 ∧ my r=0 ∧ zx r=0 ∧ zy r=0 := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_wave_master (g:=g) (γ:=γ)),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_transfer_regular g γ),
    actual_thermal_jacobi_reference M Y g] with a A master reg ref
  intro κ ω ah bh mx my zx zy u v x y O Q I X V Bx By gx gy
  have n:(0:ℝ)^2+ω^2≠0:=by simpa using pow_ne_zero 2 O
  have h:=master n Q
  have e:=qAreal_scattering_flux_match A ref h I X V
  rw [qBFTrace_mixed_pair Bx By] at e
  have zero:=(mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (sq_pos_of_pos A.radius).ne' O)
  have B:=qWave_coupled_zero_tip A reg O h I (by constructor <;> nlinarith [sq_nonneg ah,sq_nonneg bh])
  have Lx:=qLorentz_lapse_gauge_fixed (fun r p=>(B r p).1) Q.x.lapse gx
  have Ly:=qLorentz_lapse_gauge_fixed (fun r p=>(B r p).2) Q.y.lapse gy
  intro r p
  obtain ⟨x,y⟩:=B r p
  obtain ⟨m,l⟩:=Q.mass_reduced n p
  exact ⟨x,y,by simpa only [x,mul_zero] using m,by simpa only [y,mul_zero] using l,Lx r p,Ly r p⟩

#print axioms qAreal_hairy_transfer_regular
#print axioms actual_ordered_no_undamped_einstein_scalar
end
end AdS4CFT3.Scalar.Thermal
