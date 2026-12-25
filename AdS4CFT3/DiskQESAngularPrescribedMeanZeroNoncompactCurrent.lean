import AdS4CFT3.DiskQESAngularIndependentMeanZeroStateDualEndpoint

/-!
# Actual noncompact-in-depth angular current and state L² classes
The pure angular primitive of a supplied continuous
periodic mean-zero source needs no radial compact
support: its actual weighted representative is L²
by the physical chart bound and angular weight.
The measured state force itself is also L² on the
actual finite disk measure. The radial current
component is exactly zero. This separates genuine
physical angular periodicity from unnecessary radial
cutoff assumptions in the independent source model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_prescribed_continuous_source_disk_memLp {F : ℝ×ℝ→ℝ} (C : Continuous F):
    MemLp F 2 diskMeasure := by
  obtain ⟨M,M0,U⟩:=actual_prescribed_source_compact_chart_bound C
  apply (memLp_const M).mono' C.measurable.aestronglyMeasurable
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs]
  exact U x.1 (Ioo_subset_Icc_self X) x.2 (Ioc_subset_Icc_self Y)

def actualPrescribedContinuousStateForce {F : ℝ×ℝ→ℝ} (C : Continuous F):DiskGradientL2:=
  (actual_prescribed_continuous_source_disk_memLp C).toLp F

def actualMeanZeroNoncompactAngularDualCurrent {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):DiskEnergyHilbert:=
  WithLp.toLp 2 ![0,(actual_prescribed_mean_zero_weighted_current_memLp C s).toLp _]

theorem actual_mean_zero_noncompact_current_radial_zero {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):
    ((actualMeanZeroNoncompactAngularDualCurrent C s) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] fun _=>0:=
  Lp.coeFn_zero ℝ 2 diskMeasure

theorem actual_mean_zero_noncompact_current_angular_representative {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):
    ((actualMeanZeroNoncompactAngularDualCurrent C s) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>prescribedMeanZeroAngularCurrent F s x.1 x.2/sqrt (angularWeight x.1):=
  (actual_prescribed_mean_zero_weighted_current_memLp C s).coeFn_toLp

theorem actual_mean_zero_noncompact_current_saturation {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M : ℝ} (M0 : 0≤M) (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) (eps : ℝ):
    let j:=actualMeanZeroNoncompactAngularDualCurrent C eps
    ∀ᵐx ∂diskMeasure,x.1^2*((j 0 x)^2+(j 1 x)^2)≤(4/27)*(2*π*|eps| * M)^2 := by
  dsimp only
  let j:=actualMeanZeroNoncompactAngularDualCurrent C eps
  have R:=actual_mean_zero_noncompact_current_radial_zero C eps
  have T:=actual_mean_zero_noncompact_current_angular_representative C eps
  filter_upwards [R,T,ae_actual_depth,ae_actual_angular_chart] with x R0 T0 X Y
  change x.1^2*((j 0 x)^2+(j 1 x)^2)≤_
  rw [R0,T0,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,div_pow,
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  obtain ⟨N,H⟩:=actual_angular_dual_weight_sharp_bound X
  have A:=actual_prescribed_angular_primitive_bound C M0 (U x.1 (Ioo_subset_Icc_self X)) (Ioc_subset_Icc_self Y) eps
  have B:=pow_le_pow_left₀ (abs_nonneg _) A 2
  rw [sq_abs] at B
  have E:x.1^2*((prescribedMeanZeroAngularCurrent F eps x.1 x.2)^2/angularWeight x.1)=
      x.1^4*ang x.1*(prescribedMeanZeroAngularCurrent F eps x.1 x.2)^2:=by
    unfold angularWeight
    rw [div_div_eq_mul_div,div_one]
    ring
  rw [E]
  exact (mul_le_mul_of_nonneg_left B N).trans (mul_le_mul_of_nonneg_right H (sq_nonneg _))

#print axioms actual_mean_zero_noncompact_current_saturation
end AdS4CFT3.DiskQES.Angular
