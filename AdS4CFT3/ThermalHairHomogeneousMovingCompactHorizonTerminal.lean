import AdS4CFT3.ThermalHairHomogeneousMovingCompactHorizonProfile

/-! # True terminal readout of a local compact horizon profile

For a compact profile representing the physical near-horizon
field, its genuine terminal value is the actual exterior
limit of that field. Its ordinary terminal derivative is
the evaluation of its Banach derivative. Together with the
moving-coordinate parameter-limit identity this provides
a physical terminal derivative without requiring the
family to extend jointly C¹ across a moving areal horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem moving_compact_horizon_value
    {R:ℝ→ℝ} {t b:ℝ} (Rp:0<R t) (B:R t<b)
    {F:ℝ→ℝ→ℂ} {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {v:ℂ}
    (H:∀x∈Ioo (R t) b,∀ᶠ s in 𝓝 t,F s x=Q s (movingPhysicalCompactCoordinate R s x))
    (L:Tendsto (F t) (𝓝[>]R t) (𝓝 v)):
    Q t physicalCompactHorizon=v:=by
  have U:=movingPhysicalCompactCoordinate_horizon (R:=R) Rp
  have T: Tendsto (F t) (𝓝[>]R t) (𝓝 (Q t physicalCompactHorizon)):=by
    apply ((Q t).continuous.continuousAt.tendsto.comp U).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds B)] with r hr hB
    exact (H r ⟨hr,hB⟩).self_of_nhds.symm
  exact tendsto_nhds_unique T L

theorem moving_compact_horizon_terminal_complex_jet
    {R:ℝ→ℝ} {t δR b:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (B:R t<b)
    {F:ℝ→ℝ→ℂ} {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    {pH wH:ℂ}
    (QD:HasDerivAt Q Q1 t)
    (H:∀x∈Ioo (R t) b,∀ᶠ s in 𝓝 t,F s x=Q s (movingPhysicalCompactCoordinate R s x))
    (smooth:∀r∈Ioo (R t) b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t))
      (physicalArealCompactCoordinate (R t) r))
    (N:Tendsto (deriv (F t)) (𝓝[>]R t) (𝓝 pH))
    (W:Tendsto (fun r=>deriv (fun s=>F s r) t) (𝓝[>]R t) (𝓝 wH)):
    HasDerivAt (fun s=>Q s physicalCompactHorizon) (wH+δR • pH) t:=by
  have V:=moving_compact_horizon_parameter_limit D Rp B QD H smooth N
  have E:=tendsto_nhds_unique V W
  apply (fixed_BF_profile_evaluation_jet QD physicalCompactHorizon).congr_deriv
  exact (sub_eq_iff_eq_add).mp E

theorem moving_compact_horizon_real_temperature_jet
    {t:ℝ} {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {g:ℂ}
    (D:HasDerivAt (fun s=>Q s physicalCompactHorizon) g t):
    HasDerivAt (fun s=>(Q s physicalCompactHorizon).re/(4*Real.pi))
      (g.re/(4*Real.pi)) t:=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t D).div_const (4*Real.pi)

#print axioms moving_compact_horizon_terminal_complex_jet
#print axioms moving_compact_horizon_real_temperature_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
