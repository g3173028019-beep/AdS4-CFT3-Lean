import AdS4CFT3.DiskQESCovariantRegularTwoNormalTraces
import AdS4CFT3.DiskQESAngularContinuousDiskAEZero

/-! # The actual regular spatial representative has zero UV logarithmic-height

The original spatial physical graph has its actual cubic UV
bound. A smooth representative equal almost everywhere cannot
have a different continuous UV trace: apply the continuous
disk a.e.-zero theorem to the positive excess over the actual
cubic envelope, then take the true right-sided boundary limit.
Thus the temporal redshift at the rim equals one rather than
an unrelated freely chosen normalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_covariant_regular_height_uv_zero {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {φ : ℝ} (T : φ∈Ioo (0:ℝ) (2*π)):
    H (0,φ)=0 := by
  obtain ⟨m,m0,K⟩:=H0.uvCubic
  let f:=fun x:ℝ×ℝ=>max (|H x|-m*x.1^3) 0
  have C:Continuous f:=((M.heightSmooth.continuous.abs.sub (continuous_const.mul (continuous_fst.pow 3))).max continuous_const)
  have Z:f=ᵐ[diskMeasure] (fun _=>0):=by
    filter_upwards [M.heightRep,ae_actual_depth] with x E X
    have L:|H x|≤m*x.1^3:=by
      rw [←E]
      exact K x.1 (Ioo_subset_Icc_self X) x.2
    exact max_eq_right (sub_nonpos.mpr L)
  have L:∀t∈Ioo (0:ℝ) 1,f (t,φ)=0:=fun t X=>actual_continuous_disk_ae_zero_interior C Z X T
  have T0:Tendsto (fun t:ℝ=>f (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,φ))):=
    ((C.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have E0:Tendsto (fun t:ℝ=>f (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t X
    exact (L t X).symm
  have V:f (0,φ)=0:=tendsto_nhds_unique T0 E0
  change max (|H (0,φ)|-m*0^3) 0=0 at V
  simp only [zero_pow (by decide : (3:ℕ)≠0),mul_zero,sub_zero] at V
  rw [max_eq_left (abs_nonneg (H (0,φ)))] at V
  exact abs_eq_zero.mp V

theorem actual_covariant_regular_rim_redshift_one {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {φ : ℝ} (T : φ∈Ioo (0:ℝ) (2*π)):
    redshift (H (0,φ))=1 := by
  rw [actual_covariant_regular_height_uv_zero H0 M T]
  norm_num [redshift]

#print axioms actual_covariant_regular_rim_redshift_one
end AdS4CFT3.DiskQES.Covariant
