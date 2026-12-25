import AdS4CFT3.DiskQESAngularCompactDipoleQESExample

/-!
# True nonzero dipole height in the physical disk L² class
The explicit compact dipole is nonzero on a positive
physical measure rectangle inside its radial plateau
and a positive cosine sector. This verifies that its
actual reconstructed height, not merely its values at
isolated chart points, is nonzero as a measured force
and admissible weak test direction.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def compactDipolePhysicalGraph (α : ℝ):PhysicalFiniteGraph (compactChartGraph (compactDipoleChart α)):=
  compact_chart_trial_physical (compact_dipole_chart_contDiff α) (compact_dipole_chart_periodic α)
    (by norm_num : 0<(1/4:ℝ)) (by norm_num : (3/4:ℝ)<1) (compact_dipole_chart_support α)

theorem actual_compact_dipole_nonzero_rectangle {α : ℝ} (A : α≠0) {x : ℝ×ℝ}
    (X : x∈Ioo (7/16:ℝ) (9/16:ℝ) ×ˢ Ioo (π/6) (π/3)):
    compactDipoleChart α x≠0 := by
  have D:dist x.1 (1/2:ℝ)≤compactDipoleBump.rIn:=by
    change dist x.1 (1/2:ℝ)≤1/8
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [X.1.1],by linarith only [X.1.2]⟩
  have P:0<cos x.2:=cos_pos_of_mem_Ioo
    ⟨by linarith only [X.2.1,pi_pos],by linarith only [X.2.2,pi_pos]⟩
  unfold compactDipoleChart
  rw [compactDipoleBump.one_of_mem_closedBall (Metric.mem_closedBall.mpr D),mul_one]
  exact mul_ne_zero A P.ne'

theorem actual_compact_dipole_height_not_ae_zero {α : ℝ} (A : α≠0):
    ¬(compactDipoleChart α=ᵐ[diskMeasure] fun _=>0) := by
  intro H
  have L:Ioo (7/16:ℝ) (9/16:ℝ) ×ˢ Ioo (π/6) (π/3)⊆{x:ℝ×ℝ | ¬compactDipoleChart α x=0}:=
    fun _ X=>actual_compact_dipole_nonzero_rectangle A X
  have K:= measure_mono_null L (ae_iff.mp H)
  change (RadialChartMeasure.prod fullCircleVolume) (Ioo (7/16:ℝ) (9/16:ℝ) ×ˢ Ioo (π/6) (π/3))=0 at K
  rw [Measure.prod_prod] at K
  have R:RadialChartMeasure (Ioo (7/16:ℝ) (9/16:ℝ))=ENNReal.ofReal (1/8):=by
    unfold RadialChartMeasure
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left (Ioo_subset_Ioo (by norm_num) (by norm_num)),Real.volume_Ioo]
    norm_num
  have T:fullCircleVolume (Ioo (π/6) (π/3))=ENNReal.ofReal (π/6):=by
    unfold fullCircleVolume
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by positivity) (by linarith only [pi_pos]))),Real.volume_Ioo]
    ring_nf
  rw [R,T] at K
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num : 0<(1/8:ℝ))).ne'
    (ENNReal.ofReal_pos.mpr (by positivity : 0<π/6)).ne') K

theorem actual_compact_dipole_height_nonzero {α : ℝ} (A : α≠0):
    diskPhysicalHeightL2 (compactDipolePhysicalGraph α)≠0 := by
  intro E
  have H:(diskPhysicalHeightL2 (compactDipolePhysicalGraph α):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] compactDipoleChart α:=
    (physical_graph_height_memLp (compactDipolePhysicalGraph α)).coeFn_toLp
  rw [E] at H
  exact actual_compact_dipole_height_not_ae_zero A (H.symm.trans (Lp.coeFn_zero ℝ 2 diskMeasure))

#print axioms actual_compact_dipole_height_nonzero
end AdS4CFT3.DiskQES.Angular
