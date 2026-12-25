import AdS4CFT3.DiskQESAngularHomogeneousAnchorMeasuredEnergy
import AdS4CFT3.DiskQESAngularCubicSourceModeWeightedWork

/-!
# Integrable source work against the actual homogeneous boundary probe
The cubic radial source moment pairs with the ordinary
homogeneous source mode's radial derivative globally, by
the verified dual weighted L² estimate and actual anchor
radial energy. The angular current pairs on the axis strip
by its dual weighted L² estimate and actual anchor angular
energy there; near the conformal rim it pairs because the
source moment is integrable and the anchor height is
bounded. The result is actual full physical source work
for a non-normalizable boundary-source probe without
claiming the probe itself has finite full angular energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT Harmonic

theorem actual_cubic_source_anchor_work_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {C : ℝ} (C0 : 0≤C)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤C)
    (q : ℕ) (Q : 0<q) (β : ℝ)
    (BR : IntegrableOn (cubicSourceAngularSinMoment h q β) (Ioo (0:ℝ) (1/2)) volume):
    IntegrableOn (fun t=>cubicSourceRadialCosMoment h q β t*deriv (U (q:ℝ)) t) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>cubicSourceAngularSinMoment h q β t*U (q:ℝ) t) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioo (1/2:ℝ) 1)
  let σ:=volume.restrict (Ioo (0:ℝ) (1/2))
  let A:=cubicSourceRadialCosMoment h q β
  let B0:=cubicSourceAngularSinMoment h q β
  let v:=U (q:ℝ)
  obtain ⟨R,W⟩:=actual_cubic_source_mode_normalized_memLp H C0 D q β
  have R0:IntegrableOn (fun t=>A t*deriv v t) (Ioo (0:ℝ) 1) volume:=by
    apply (R.integrable_mul (positive_anchor_radial_memLp q Q)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    change (A t/sqrt (radialWeight t))*(sqrt (radialWeight t)*deriv v t)=A t*deriv v t
    field_simp [(sqrt_pos.mpr P).ne']
  have W0:MemLp (fun t=>B0 t/sqrt (angularWeight t)) 2 ν:=
    W.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  have W1:IntegrableOn (fun t=>B0 t*v t) (Ioo (1/2:ℝ) 1) volume:=by
    apply (W0.integrable_mul (positive_anchor_angular_axis_memLp q Q)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (1/2:ℝ) 1) measurableSet_Ioo] with t T
    have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
    have P:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T0.1) (ang_pos T0))
    change (B0 t/sqrt (angularWeight t))*(sqrt (angularWeight t)*v t)=B0 t*v t
    field_simp [(sqrt_pos.mpr P).ne']
  have W2:IntegrableOn (fun t=>B0 t*v t) (Ioo (0:ℝ) (1/2)) volume:=by
    have K:Integrable (fun t=> (1+(q:ℝ))*|B0 t|) σ:=BR.abs.const_mul _
    have V:MixedModeResponse q (fun _=>0) v:=positive_anchor_physical_C2 q
    have VC:ContinuousOn v (Ioo (0:ℝ) (1/2)):=fun t T=>
      (V.jets t ⟨T.1,T.2.trans (by norm_num)⟩).1.continuousAt.continuousWithinAt
    apply K.mono' (BR.aestronglyMeasurable.mul (VC.aestronglyMeasurable measurableSet_Ioo))
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (1/2)) measurableSet_Ioo] with t T
    change ‖B0 t*v t‖≤(1+(q:ℝ))*|B0 t|
    rw [Real.norm_eq_abs,abs_mul,mul_comm (1+(q:ℝ)) (|B0 t|)]
    exact mul_le_mul_of_nonneg_left (positive_anchor_bound Q ⟨T.1,T.2.trans (by norm_num)⟩) (abs_nonneg _)
  have W3:IntervalIntegrable (fun t=>B0 t*v t) volume 0 (1/2):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr W2
  have W4:IntervalIntegrable (fun t=>B0 t*v t) volume (1/2) 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr W1
  exact ⟨R0,(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (W3.trans W4)⟩

#print axioms actual_cubic_source_anchor_work_integrable
end AdS4CFT3.DiskQES.Angular
