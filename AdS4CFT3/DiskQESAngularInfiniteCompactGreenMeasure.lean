import AdS4CFT3.DiskQESAngularInfiniteCompactGreenSlices

/-!
# The compact physical strip measure and all genuine Green summands

The compact Green identity integrates over the real product
measure (r,s] × (0,2π], obtained by restricting the complete
physical disk measure. The radial and angular current work
are separately integrable by weighted L² energy. The
actual current derivatives times an arbitrary admissible
test height are integrable on the compact strip, from their
joint continuity and the test's true uniform UV bound.
These facts allow Fubini without assuming joint continuity
of every derivative of an arbitrary physical test.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance compactGreenDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def compactGreenMeasure (r s : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioc r s)).prod (volume.restrict (Ioc (0:ℝ) (2*π)))

def compactGreenStrip (r s : ℝ) : Set (ℝ×ℝ) := Ioc r s ×ˢ univ

theorem compact_green_measure_restrict {r s : ℝ} (R : 0<r) (S : s<1):
    compactGreenMeasure r s=diskMeasure.restrict (compactGreenStrip r s) := by
  have A:Ioc r s⊆Ioo (0:ℝ) 1:=fun x X=>⟨R.trans X.1,X.2.trans_lt S⟩
  unfold compactGreenMeasure diskMeasure compactGreenStrip
  rw [←Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict_of_subset A]

theorem compact_green_measure_le {r s : ℝ} (R : 0<r) (S : s<1):compactGreenMeasure r s≤diskMeasure := by
  rw [compact_green_measure_restrict R S];exact Measure.restrict_le_self

theorem compact_green_ae_radial {r s : ℝ}:∀ᵐ x ∂compactGreenMeasure r s,x.1∈Ioc r s := by
  unfold compactGreenMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t X
  exact Eventually.of_forall fun _=>X

theorem compact_green_ae_chart {r s : ℝ}:∀ᵐ x ∂compactGreenMeasure r s,x∈Icc r s ×ˢ Icc (0:ℝ) (2*π) := by
  unfold compactGreenMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t X
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ Y
  exact ⟨Ioc_subset_Icc_self X,Ioc_subset_Icc_self Y⟩

theorem compact_green_measure_le_rectangle {r s : ℝ} (R : 0<r) (S : s<1):
    compactGreenMeasure r s≤diskMeasure.restrict (Icc r s ×ˢ Icc (0:ℝ) (2*π)) := by
  unfold compactGreenMeasure diskMeasure
  rw [←Measure.prod_restrict]
  have A:Icc r s ∩ Ioo (0:ℝ) 1=Icc r s:=Set.inter_eq_left.mpr (fun x X=>⟨R.trans_le X.1,X.2.trans_lt S⟩)
  have B:Icc (0:ℝ) (2*π) ∩ Ioc (0:ℝ) (2*π)=Ioc (0:ℝ) (2*π):=Set.inter_eq_right.mpr Ioc_subset_Icc_self
  rw [Measure.restrict_restrict measurableSet_Icc,A,Measure.restrict_restrict measurableSet_Icc,B]
  exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl

theorem physical_radial_cross_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    Integrable (fun x=>linearRadial h x.1 x.2*graphRadial g x.1 x.2) diskMeasure := by
  apply ((physical_weighted_R_memLp H).integrable_mul (physical_weighted_R_memLp G)).congr
  filter_upwards [ae_actual_depth] with x X
  have P:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  change (sqrt (radialWeight x.1)*graphRadial h x.1 x.2)*(sqrt (radialWeight x.1)*graphRadial g x.1 x.2)=_
  unfold linearRadial
  calc
    _=(sqrt (radialWeight x.1))^2*graphRadial h x.1 x.2*graphRadial g x.1 x.2:=by ring
    _=_:=by rw [sq_sqrt P]

theorem physical_angular_cross_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    Integrable (fun x=>linearAngular h x.1 x.2*graphAngular g x.1 x.2) diskMeasure := by
  apply ((physical_weighted_A_memLp H).integrable_mul (physical_weighted_A_memLp G)).congr
  filter_upwards [ae_actual_depth] with x X
  have P:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  change (sqrt (angularWeight x.1)*graphAngular h x.1 x.2)*(sqrt (angularWeight x.1)*graphAngular g x.1 x.2)=_
  unfold linearAngular
  calc
    _=(sqrt (angularWeight x.1))^2*graphAngular h x.1 x.2*graphAngular g x.1 x.2:=by ring
    _=_:=by rw [sq_sqrt P]

theorem compact_continuous_times_physical_height {r s : ℝ} (R : 0<r) (S : s<1)
    {f : ℝ×ℝ→ℝ} (F : ContinuousOn f (Icc r s ×ˢ Icc (0:ℝ) (2*π)))
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>f x*g x.1 x.2) (compactGreenMeasure r s) := by
  have C : IsCompact (Icc r s ×ˢ Icc (0:ℝ) (2*π)):=isCompact_Icc.prod isCompact_Icc
  have I0:IntegrableOn f (Icc r s ×ˢ Icc (0:ℝ) (2*π)) diskMeasure:=F.integrableOn_compact C
  have I:Integrable f (compactGreenMeasure r s):=
    (show Integrable f (diskMeasure.restrict (Icc r s ×ˢ Icc (0:ℝ) (2*π))) from I0).mono_measure (compact_green_measure_le_rectangle R S)
  have Gm:AEStronglyMeasurable (fun x=>g x.1 x.2) (compactGreenMeasure r s):=G.measuredHeight.aestronglyMeasurable
  obtain ⟨K,K0,B⟩:=G.uvCubic
  apply (I.norm.mul_const K).mono' (I.aestronglyMeasurable.mul Gm)
  filter_upwards [compact_green_ae_chart (r:=r) (s:=s)] with x X
  have T:x.1∈Icc (0:ℝ) 1:=⟨R.le.trans X.1.1,X.1.2.trans S.le⟩
  have L:‖g x.1 x.2‖≤K:=by
    rw [Real.norm_eq_abs];exact (B x.1 T x.2).trans (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ T.1 T.2 : x.1^3≤1) K0])
  change ‖f x*g x.1 x.2‖≤‖f x‖*K
  rw [norm_mul];exact mul_le_mul_of_nonneg_left L (norm_nonneg _)

theorem infinite_compact_green_integrability {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    Integrable (fun x=>infiniteRadialWeakDensity n α j g x.1 x.2) (compactGreenMeasure r s) ∧
    Integrable (fun x=>infiniteAngularWeakDensity n α j g x.1 x.2) (compactGreenMeasure r s) := by
  have P:=infinite_closed_graph_physical H α O
  let d:=(s+1)/2
  have SD:s<d:=by dsimp [d];linarith only [S]
  have D:d<1:=by dsimp [d];linarith only [S]
  have ⟨A,B⟩:=actual_infinite_current_derivatives_continuous_on_strip H α R RS.le SD D
  have E: Icc r s ×ˢ Icc (0:ℝ) (2*π)⊆Icc r s ×ˢ univ:=fun x X=>⟨X.1,mem_univ _⟩
  exact ⟨(compact_continuous_times_physical_height R S (A.mono E) G).add
      ((physical_radial_cross_integrable P G).mono_measure (compact_green_measure_le R S)),
    (compact_continuous_times_physical_height R S (B.mono E) G).add
      ((physical_angular_cross_integrable P G).mono_measure (compact_green_measure_le R S))⟩

#print axioms infinite_compact_green_integrability
end AdS4CFT3.DiskQES.Angular
