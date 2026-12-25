import AdS4CFT3.ThermalHairHomogeneousCompletePhysicalSourceSpectrum

/-!
# The genuine homogeneous normalized real-growing field and BF pair are real

The horizon normalization is the actual real radius R. For a real
growth parameter n≥0 the true physical master coefficients and
optical phase are real, so complex conjugation preserves the
solution and its finite regular advanced trace. The checked global
same-frequency uniqueness then identifies the conjugate with the
original field. The genuine strong BF terminal limits therefore
are real individually, including at the static selected centre.
This is stronger than merely making the projective ratio β/α real.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem real_optical_rows_conjugate
    {R n:ℝ} {s U:ℝ→ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η):
    RealOpticalMasterRows R (n:ℂ) s U (fun r=>conj (ψ r)) (fun r=>conj (η r)):=by
  constructor
  · intro r hr
    simpa only [Complex.star_def,map_div₀,Complex.conj_ofReal] using (H.field r hr).star
  · intro r hr
    simpa only [Complex.star_def,map_div₀,map_mul,map_add,map_pow,Complex.conj_ofReal] using (H.normal r hr).star

theorem real_advanced_trace_conjugate
    {R n:ℝ} {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (T:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c bH cH):
    HomogeneousAdvancedTrace R s τ (n:ℂ) (fun r=>conj (ψ r)) (fun r=>conj (η r))
      (fun r=>conj (b r)) (fun r=>conj (c r)) (conj bH) (conj cH):=by
  refine ⟨Complex.continuous_conj.continuousAt.tendsto.comp T.size,
    Complex.continuous_conj.continuousAt.tendsto.comp T.gradient,?_,?_⟩
  · filter_upwards [T.field] with r e
    exact (by
      have q:=congrArg conj e
      simpa only [map_mul,←Complex.exp_conj,Complex.conj_ofReal] using q)
  · filter_upwards [T.normal] with r e
    have q:=congrArg conj e
    simpa only [map_mul,map_add,←Complex.exp_conj,Complex.conj_ofReal] using q

theorem ActualHomogeneousJostData.actual_real_optical_normalization
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0≤n):
    ∀r>P.R,conj (J.ψ (n:ℂ) r)=J.ψ (n:ℂ) r∧
      conj (J.η (n:ℂ) r)=J.η (n:ℂ) r:=by
  have nz:(n:ℂ)∈closedLaplace:=np
  have H:=J.real_rows B T nz
  have A:=(J.physical_rows B T nz).2
  have C:=real_optical_rows_conjugate H
  have AC:=real_advanced_trace_conjugate A
  have Q:OpticalMasterRows P.R P.g (n:ℂ) (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) (fun r=>conj (J.ψ (n:ℂ) r))
      (fun r=>conj (J.η (n:ℂ) r)):=by
    constructor
    · exact C.field
    · intro r hr
      rw [actual_homogeneous_potential_readout B hr]
      exact C.normal r hr
  have E:=actual_homogeneous_regular_advanced_uniqueness B T
    (fun r hr=>by simpa only [one_div] using J.background.clock r hr) np Q
    (J.physical_rows B T nz).1 AC A
  intro r hr
  simpa only [Complex.conj_ofReal,div_self (Complex.ofReal_ne_zero.mpr T.radius.ne'),one_mul] using E r hr

theorem ActualHomogeneousJostData.actual_real_BF_normalization
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0≤n):
    (J.α (n:ℂ)).im=0∧(J.β (n:ℂ)).im=0:=by
  have nz:(n:ℂ)∈closedLaplace:=np
  have BF:=J.physical_BF B T nz
  have E:=J.actual_real_optical_normalization B T np
  have normal:∀ᶠ r in atTop, (homogeneousBFNormal P.s (J.ψ (n:ℂ)) (J.η (n:ℂ)) r).im=0:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    apply Complex.conj_eq_iff_im.mp
    unfold homogeneousBFNormal homogeneousBFValue
    simp only [map_mul,map_add,map_div₀,Complex.conj_ofReal,(E r hr).1,(E r hr).2]
    rw [map_ofNat]
  have α: (J.α (n:ℂ)).im=0:=by
    have L:=Complex.continuous_im.continuousAt.tendsto.comp (actual_homogeneous_BF_normal_limit B.mupos BF)
    exact tendsto_nhds_unique L (tendsto_const_nhds.congr' (normal.mono fun _ h=>h.symm))
  have response:∀ᶠ r in atTop,(homogeneousBFValue (J.ψ (n:ℂ)) r-dynBFLog P.mu r*J.α (n:ℂ)).im=0:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    apply Complex.conj_eq_iff_im.mp
    unfold homogeneousBFValue dynBFLog
    simp only [map_sub,map_mul,map_div₀,Complex.conj_ofReal,(E r hr).1,Complex.conj_eq_iff_im.mpr α]
  have β:(J.β (n:ℂ)).im=0:=by
    have L:=Complex.continuous_im.continuousAt.tendsto.comp BF.response
    exact tendsto_nhds_unique L (tendsto_const_nhds.congr' (response.mono fun _ h=>h.symm))
  exact ⟨α,β⟩

#print axioms ActualHomogeneousJostData.actual_real_optical_normalization
#print axioms ActualHomogeneousJostData.actual_real_BF_normalization
end AdS4CFT3.Scalar.Thermal.Homogeneous
