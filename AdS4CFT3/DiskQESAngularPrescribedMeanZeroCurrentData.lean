import AdS4CFT3.DiskQESAngularPrescribedMeanZeroAngularPrimitive

/-!
# Actual physical weighted dual data for general prescribed mean-zero sources
The independent source's true periodic angular primitive
has size bounded by 2π|s|M on the measured chart if
|F|≤M there. Since physical angular weight is ≥1,
its true weighted L² representative is finite.
Strict radial support, genuine angular derivative,
and periodicity supply the complete actual compact
current data. The source need not be a single mode
or manufactured from a known nonlinear graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_prescribed_source_compact_chart_bound {F : ℝ×ℝ→ℝ} (C : Continuous F):
    ∃M≥0,∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M := by
  obtain ⟨M,L⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn C.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro t T φ P
  exact (by simpa only [Real.norm_eq_abs] using L (t,φ) ⟨T,P⟩ :
    |F (t,φ)|≤M).trans (le_max_right _ _)

theorem actual_prescribed_angular_primitive_bound {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M t φ : ℝ} (M0 : 0≤M) (P : ∀η∈Icc (0:ℝ) (2*π),|F (t,η)|≤M)
    (T : φ∈Icc (0:ℝ) (2*π)) (s : ℝ):
    |prescribedMeanZeroAngularCurrent F s t φ|≤2*π*|s| * M := by
  have D:Continuous (fun η:ℝ=>F (t,η)):=C.comp (continuous_const.prodMk continuous_id)
  have A:|(∫η in (0:ℝ)..φ,F (t,η))|≤(∫η in (0:ℝ)..φ,|F (t,η)|):=
    intervalIntegral.abs_integral_le_integral_abs T.1
  have B:(∫η in (0:ℝ)..φ,|F (t,η)|)≤(∫_:ℝ in (0:ℝ)..φ,M):=by
    apply intervalIntegral.integral_mono_on T.1 (D.abs.intervalIntegrable 0 φ) intervalIntegrable_const
    intro η Y
    exact P η ⟨Y.1,Y.2.trans T.2⟩
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at B
  unfold prescribedMeanZeroAngularCurrent
  rw [abs_mul]
  have K:=mul_le_mul_of_nonneg_left (A.trans B) (abs_nonneg s)
  exact K.trans (by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T.2 M0) (abs_nonneg s)])

theorem actual_prescribed_mean_zero_weighted_current_memLp {F : ℝ×ℝ→ℝ} (C : Continuous F) (s : ℝ):
    MemLp (fun x:ℝ×ℝ=>prescribedMeanZeroAngularCurrent F s x.1 x.2/sqrt (angularWeight x.1)) 2 diskMeasure := by
  obtain ⟨M,M0,B⟩:=actual_prescribed_source_compact_chart_bound C
  have K:=actual_prescribed_angular_primitive_continuous C s
  have P:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  apply (memLp_const (2*π*|s| * M)).mono' (K.measurable.div (continuous_sqrt.measurable.comp P)).aestronglyMeasurable
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  have G:1≤sqrt (angularWeight x.1):=by
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (actual_angular_weight_at_least_one X)
  change ‖prescribedMeanZeroAngularCurrent F s x.1 x.2/sqrt (angularWeight x.1)‖≤_
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le G)]
  exact (div_le_self (abs_nonneg _) G).trans
    (actual_prescribed_angular_primitive_bound C M0 (B x.1 (Ioo_subset_Icc_self X)) (Ioc_subset_Icc_self Y) s)

theorem actual_prescribed_mean_zero_compact_current_data {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) (s : ℝ):
    CompactPhysicalCurrentData a b compactDipoleDualRadialCurrent (prescribedMeanZeroAngularCurrent F s) := by
  have E:∀t∉Ioo a b,t∉Icc a₀ b₀:=fun t X Y=>X ⟨L.trans_le Y.1,Y.2.trans_lt R⟩
  refine ⟨A,O,B,?_,?_,?_,?_,actual_prescribed_angular_primitive_periodic C P Z s,?_,?_,?_,?_,?_,
    actual_prescribed_mean_zero_weighted_current_memLp C s,?_,?_⟩
  · intro t φ
    exact differentiableAt_const _
  · intro t φ
    exact (actual_prescribed_angular_primitive_derivative C s t φ).differentiableAt
  · rw [compact_dipole_dual_radial_div]
    exact continuous_const
  · rw [actual_prescribed_angular_primitive_divergence C s]
    exact C.const_mul s
  · intro t T φ
    rfl
  · intro t T φ
    exact actual_prescribed_angular_primitive_support S (E t T) s φ
  · intro x X
    rw [compact_dipole_dual_radial_div]
  · intro x X
    rw [actual_prescribed_angular_primitive_divergence C s]
    change s*F x=0
    rw [S x (E x.1 X),mul_zero]
  · have E0:(fun x:ℝ×ℝ=>compactDipoleDualRadialCurrent x.1 x.2/sqrt (radialWeight x.1))=fun _=>0:=by
      funext x
      unfold compactDipoleDualRadialCurrent
      rw [zero_div]
    rw [E0]
    exact memLp_const 0
  · rw [compact_dipole_dual_radial_div]
    exact memLp_const 0
  · rw [actual_prescribed_angular_primitive_divergence C s]
    exact (actual_compact_chart_continuous_support_memLp C S).const_mul s

#print axioms actual_prescribed_mean_zero_compact_current_data
end AdS4CFT3.DiskQES.Angular
