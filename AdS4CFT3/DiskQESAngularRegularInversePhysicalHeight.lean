import AdS4CFT3.DiskQESAngularRegularRimCutStrongEnergy
import AdS4CFT3.DiskQESAngularUniformHeightL2Identification

/-! # Actual reconstructed height of the regular compatible inverse

The constructed rim-cutoff physical graphs converge uniformly to
the literal anchored primitive, not just in weighted gradient norm:
|h−χδ h|≤m δ on the entire closed physical chart. The
canonical physical height operator of the reconstructed closed
gradient is therefore exactly the primitive a.e. This identifies
the actual geometry on which the prescribed affine entropy acts.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem regular_inverse_primitive_memLp {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    MemLp (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) 2 diskMeasure := by
  obtain ⟨m,M,H⟩:=regular_inverse_model_quadratic_rim_bound S
  refine MemLp.of_bound (anchored_regular_primitive_continuous S.radialSmooth.continuous).measurable.aestronglyMeasurable m ?_
  filter_upwards [ae_actual_depth] with x T
  rw [Real.norm_eq_abs]
  exact (H x.1 (Ioo_subset_Icc_self T) x.2).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le) M)

theorem regular_inverse_rim_cut_height_uniform_error {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    ∃m≥0,∀δ>0,∀t∈Icc (0:ℝ) 1,∀φ,
      |regularInverseRimCutGraph δ R t φ-anchoredRegularPhysicalPrimitive R t φ|≤m*δ := by
  obtain ⟨m,M,H⟩:=regular_inverse_model_quadratic_rim_bound S
  refine ⟨m,M,?_⟩
  intro δ D t T φ
  have Z:0<t+δ:=add_pos_of_nonneg_of_pos T.1 D
  have Q:physicalRationalRimCut δ t-1= -(δ/(t+δ)):=by
    unfold physicalRationalRimCut
    field_simp [Z.ne'];ring
  unfold regularInverseRimCutGraph
  rw [←sub_one_mul,Q,abs_mul,abs_neg,abs_of_nonneg (div_nonneg D.le Z.le)]
  calc
    _≤δ/(t+δ)*(m*t^2):=mul_le_mul_of_nonneg_left (H t T φ) (div_nonneg D.le Z.le)
    _≤m*δ:=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ Z).mpr
      have B:t^2≤t:=by nlinarith only [mul_nonneg T.1 (sub_nonneg.mpr T.2)]
      have C:t^2≤t+δ:=by linarith only [B,D]
      nlinarith only [mul_le_mul_of_nonneg_left C (mul_nonneg M D.le)]

theorem regular_inverse_rim_cut_height_uniform_limit {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    TendstoUniformlyOn (fun n=>measuredGraphHeight (regularInverseRimCutGraph (vanishingPrimalRegularizer n) R))
      (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) atTop infinitePhysicalChart := by
  obtain ⟨m,M,H⟩:=regular_inverse_rim_cut_height_uniform_error S
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E
  have L:Tendsto (fun n=>m*vanishingPrimalRegularizer n) atTop (𝓝 0):=by
    simpa only [mul_zero] using vanishing_primal_regularizer_limit.const_mul m
  filter_upwards [L.eventually_lt_const E] with n N x X
  rw [Real.dist_eq,abs_sub_comm]
  exact (H _ (vanishing_primal_regularizer_pos n) x.1 X.1 x.2).trans_lt N

theorem actual_regular_inverse_canonical_height {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    (V : u∈periodicPhysicalClosure H P):
    (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2)=ᵐ[diskMeasure]
      (periodicHeightOperator H P ⟨u,V⟩:DiskGradientL2) := by
  exact actual_periodic_uniform_height_identification H P
    (fun n=>regular_rim_cut_graph_admissible S (vanishing_primal_regularizer_pos n))
    (fun _=>regular_inverse_rim_cut_periodic S _) V (regular_inverse_rim_cut_strong_energy_limit S)
    (regular_inverse_primitive_memLp S) (regular_inverse_rim_cut_height_uniform_limit S)

#print axioms actual_regular_inverse_canonical_height
end AdS4CFT3.DiskQES.Angular
