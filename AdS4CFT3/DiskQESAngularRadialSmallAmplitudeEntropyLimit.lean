import AdS4CFT3.DiskQESAngularRadialExactDualEntropyIntegral

/-!
# Genuine small-amplitude limit of the exact radial physical entropy

The unit-amplitude tail current J₁ gives the actual
integrable weighted norm density Q=J₁²/p. The exact
dual density rationalizes to
  ε² Q/(1+sqrt(1−ε²t²Q)).
For every sufficiently small positive amplitude the
original full physical entropy infimum equals the
exact dual density integral. Dominated convergence
then gives min S_gen(ε)/ε → −π ∫ Q, in the
normalization of this problem. This is an actual
nonperturbative-to-Jacobi cross-check using supplied
radial L² state data, not a formal series exchange.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def radialUnitCurrentNormDensity (F : ℝ→ℝ) (t : ℝ):ℝ:=
  (radialAffineStateCurrent 1 F t)^2/radialWeight t

theorem radial_unit_current_norm_density_integrable {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):
    IntegrableOn (radialUnitCurrentNormDensity F) (Ioo (0:ℝ) 1) volume := by
  let j:=generalRadialNaturalCurrent S 1
  have I:Integrable (fun x=>(j 0 x)^2) diskMeasure:=(Lp.memLp (j 0)).integrable_sq
  have A:(fun x=>(j 0 x)^2)=ᵐ[diskMeasure] (fun x=>radialUnitCurrentNormDensity F x.1):=by
    filter_upwards [(general_radial_natural_current_representatives S 1).1,ae_actual_depth] with x R X
    unfold radialUnitCurrentNormDensity
    rw [R,div_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
  exact (Integrable.comp_fst_iff actual_full_circle_measure_nonzero).mp (I.congr A)

theorem radial_unit_current_norm_density_nonneg (F : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0≤radialUnitCurrentNormDensity F t:=div_nonneg (sq_nonneg _) (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le

theorem radial_state_current_unit_scale (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):
    radialAffineStateCurrent eps F t=eps*radialAffineStateCurrent 1 F t := by
  unfold radialAffineStateCurrent
  ring

theorem radial_state_gap_unit_scale (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):
    exactRadialCurrentGap t (radialAffineStateCurrent eps F t)=
      1-eps^2*t^2*radialUnitCurrentNormDensity F t := by
  unfold exactRadialCurrentGap radialUnitCurrentNormDensity
  rw [radial_state_current_unit_scale eps F t]
  ring

def radialSmallAmplitudeNormalizedDensity (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  radialUnitCurrentNormDensity F t/(1+sqrt (1-eps^2*t^2*radialUnitCurrentNormDensity F t))

theorem radial_dual_density_rationalization (eps : ℝ) (F : ℝ→ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1)
    (G : 0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    radialPhysicalDualDensity eps F t=eps^2*radialSmallAmplitudeNormalizedDensity eps F t := by
  let Q:=radialUnitCurrentNormDensity F t
  let b:=sqrt (1-eps^2*t^2*Q)
  have B0:0≤b:=sqrt_nonneg _
  have B2:b^2=1-eps^2*t^2*Q:=by
    apply sq_sqrt
    rw [←radial_state_gap_unit_scale]
    exact G
  unfold radialPhysicalDualDensity radialSmallAmplitudeNormalizedDensity
  rw [radial_state_gap_unit_scale]
  change (1-b)/t^2=eps^2*(Q/(1+b))
  field_simp [T.1.ne',(show 0<1+b by positivity).ne']
  nlinarith only [B2]

theorem radial_normalized_dual_density_integral_limit {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):
    Tendsto (fun eps:ℝ=>∫t in Ioo (0:ℝ) 1,radialSmallAmplitudeNormalizedDensity eps F t)
      (𝓝[>] 0) (𝓝 ((∫t in Ioo (0:ℝ) 1,radialUnitCurrentNormDensity F t)/2)) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let Q:=radialUnitCurrentNormDensity F
  let f:=fun eps:ℝ=>radialSmallAmplitudeNormalizedDensity eps F
  have I:Integrable Q μ:=radial_unit_current_norm_density_integrable S
  have AM:AEMeasurable Q μ:=I.aestronglyMeasurable.aemeasurable
  have FM:∀ᶠeps:ℝ in 𝓝[>] 0,AEStronglyMeasurable (f eps) μ:=by
    apply Eventually.of_forall
    intro eps
    have A:AEMeasurable (fun t:ℝ=>1-eps^2*t^2*Q t) μ:=aemeasurable_const.sub
      ((aemeasurable_const.mul (measurable_id.aemeasurable.pow_const (2:ℕ))).mul AM)
    exact (AM.div (aemeasurable_const.add (continuous_sqrt.measurable.comp_aemeasurable A))).aestronglyMeasurable
  have FB:∀ᶠeps:ℝ in 𝓝[>] 0,∀ᵐt ∂μ,‖f eps t‖≤Q t:=by
    apply Eventually.of_forall
    intro eps
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
    have Q0:0≤Q t:=radial_unit_current_norm_density_nonneg F T
    change ‖Q t/(1+sqrt (1-eps^2*t^2*Q t))‖≤Q t
    rw [Real.norm_of_nonneg (div_nonneg Q0 (by positivity))]
    exact div_le_self Q0 (le_add_of_nonneg_right (sqrt_nonneg _))
  have L:∀ᵐt ∂μ,Tendsto (fun eps=>f eps t) (𝓝[>] 0) (𝓝 (Q t/2)):=by
    apply ae_of_all;intro t
    have C:ContinuousAt (fun eps:ℝ=>f eps t) 0:=by unfold f radialSmallAmplitudeNormalizedDensity;fun_prop (disch:=norm_num)
    have V:f 0 t=Q t/2:=by unfold f radialSmallAmplitudeNormalizedDensity Q;norm_num
    rw [←V]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  have D:=tendsto_integral_filter_of_dominated_convergence Q FM FB I L
  rw [integral_div] at D
  exact D

theorem actual_radial_entropy_infimum_small_amplitude_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):
    Tendsto (fun eps:ℝ=>(sInf (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (generalRadialDiskForce S)) u eps)))/eps)
      (𝓝[>] 0) (𝓝 (-π*(∫t in Ioo (0:ℝ) 1,radialUnitCurrentNormDensity F t))) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have U:=radial_normalized_dual_density_integral_limit S
  have V:=U.const_mul (-2*π)
  have W: -2*π*((∫t,radialUnitCurrentNormDensity F t ∂μ)/2)=-π*(∫t,radialUnitCurrentNormDensity F t ∂μ):=by ring
  change Tendsto (fun eps=>-2*π*(∫t,radialSmallAmplitudeNormalizedDensity eps F t ∂μ)) _ (𝓝 _) at V
  rw [W] at V
  apply V.congr'
  filter_upwards [Ioo_mem_nhdsGT (radial_reference_amplitude_pos F)] with eps T
  have L:eps*radialAffineSourceNorm F<1:=
    (mul_le_mul_of_nonneg_right T.2.le (radial_affine_source_norm_nonneg F)).trans_lt (radial_reference_small_state S).small
  have D:0<radialAffineSmallSourceGap eps F:=radial_affine_small_source_gap_pos T.1.le L
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=
    fun t X=>D.le.trans (radial_affine_current_uniform_gap T.1.le S.sourceL2 X)
  have B:radialStatePeakSaturation eps F≤1:=
    (actual_radial_feasible_dual_iff_peak_nonsupercritical H P S eps).mp ⟨_,general_radial_current_certificate H P S eps G⟩
  rw [actual_radial_original_entropy_infimum_integral H P S T.1 B]
  have R:(∫t in Ioo (0:ℝ) 1,radialPhysicalDualDensity eps F t)=
      eps^2*(∫t in Ioo (0:ℝ) 1,radialSmallAmplitudeNormalizedDensity eps F t):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t X
    exact radial_dual_density_rationalization eps F X (G t X)
  rw [R]
  field_simp [T.1.ne'] <;>ring

#print axioms actual_radial_entropy_infimum_small_amplitude_limit
end AdS4CFT3.DiskQES.Angular
