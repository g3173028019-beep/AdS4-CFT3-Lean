import AdS4CFT3.ThermofieldHRTSubtractedUV

/-!
# Verified boundary limits for the physical connected branch

The single physical cutoff ε tends to zero separately on every
ordinary turned saddle. Its boundary time and subtracted spatial area
converge to full-boundary expressions. A positive late-time lower
barrier continues to hold after taking that limit; it is not inferred
by interchanging two limits of a cutoff inequality.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

theorem cutoff_source_limit {r : ℝ} (R : 1<r) :
    Tendsto (fun ε=>cutoffS ε r) (𝓝[>] (0:ℝ)) (𝓝[Icc (0:ℝ) 1] 1) := by
  have C : Continuous (fun ε=>cutoffS ε r) := (continuous_const.sub (continuous_id.div_const r)).sqrt
  have V : cutoffS 0 r=1 := by simp [cutoffS]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · rw [←V]; exact C.continuousAt.continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
    exact ⟨(actual_cut E R).1.le,(actual_cut E R).2.1.le⟩

theorem cutoff_primitive {r : ℝ} (R : 1<r) (f : ℝ→ℝ) (C : ContinuousOn f (Icc (0:ℝ) 1)) :
    Tendsto (fun ε=>∫s in (0:ℝ)..cutoffS ε r,f s) (𝓝[>] (0:ℝ)) (𝓝 (∫s in (0:ℝ)..1,f s)) := by
  have I : IntegrableOn f (uIcc (0:ℝ) 1) := by rw [uIcc_of_le zero_le_one]; exact C.integrableOn_Icc
  have P : ContinuousOn (fun x:ℝ=>∫s in (0:ℝ)..x,f s) (Icc (0:ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval I
  exact (P 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp (cutoff_source_limit R)

theorem cutoff_time_limit {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) :
    Tendsto (fun ε=>cutoffTime α ε r) (𝓝[>] (0:ℝ)) (𝓝 (physicalTime α r)) := by
  have C : ContinuousOn (timeElement α r) (Icc 0 1) := fun s U=>(closed_integrands A S R U).1.continuousWithinAt
  have Z : ContinuousAt (tortoise α) 0 := (tortoise_d A S ⟨le_rfl,(zero_lt_one.trans (max_depth_properties A S).1).le⟩ (by norm_num)).continuousAt
  have T := ((cutoff_primitive R.1 _ C).const_add (-tortoise α r)).add (Z.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  rw [boundary_clock,add_zero] at T; exact T

theorem cutoff_area_limit {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) :
    Tendsto (fun ε=>renArea α ε r) (𝓝[>] (0:ℝ)) (𝓝 (physicalArea α r)) := by
  have C : ContinuousOn (timeElement α r) (Icc 0 1) := fun s U=>(closed_integrands A S R U).1.continuousWithinAt
  have D : ContinuousOn (UVFinite α r) (Icc 0 1) := fun s U=>(closed_integrands A S R U).2.continuousWithinAt
  have H := (((cutoff_primitive R.1 _ C).const_mul (turnEnergy α r)).add (cutoff_primitive R.1 _ D)).sub_const (1/r)
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
  have P := cutoff_identity A S R E
  have F := finite_Rest_subtracted A S E R
  unfold cutoffTime rightV delay at P
  linarith only [P,F]

theorem physical_time_late {α : ℝ} (A : 0≤α) (S : α<3) : Tendsto (physicalTime α) (𝓝[<] (maxDepth α)) atTop := by
  have E : (1/2:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have Q : Tendsto (fun r=>delay α r 1) (𝓝[<] (maxDepth α)) atTop := by
    apply tendsto_atTop_mono' _ _ (late_EF_delay A S E)
    filter_upwards [Ioo_mem_nhdsLT (max_depth_properties A S).1] with r R
    have d := actual_cut E R.1
    have I : IntervalIntegrable (timeElement α r) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
      exact fun s U=>(closed_integrands A S R U).1.continuousWithinAt
    have N : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] timeElement α r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s U
      obtain ⟨P,B⟩:=closed_tip_den A S R (Ioc_subset_Icc_self U)
      exact (div_pos (mul_pos (by norm_num) (zero_lt_one.trans R.1)) (mul_pos P B)).le
    exact intervalIntegral.integral_mono_interval le_rfl d.1.le d.2.1.le N I
  have H := Q.atTop_add (finite_matching_constant A S).neg
  apply H.congr; intro r; unfold physicalTime rightV; ring

theorem physical_subtraction (α r : ℝ) :
    physicalArea α r-turnEnergy α r*physicalTime α r=
      (∫s in (0:ℝ)..1,UVFinite α r s)-1/r+turnEnergy α r*tortoise α r := by
  unfold physicalArea physicalTime rightV; ring

#print axioms cutoff_area_limit
#print axioms physical_time_late
end AdS4CFT3.ThermofieldHRT
