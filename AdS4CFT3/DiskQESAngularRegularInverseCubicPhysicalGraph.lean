import AdS4CFT3.DiskQESAngularRegularStrongEulerRimOrder

/-! # The actual regular inverse primitive has a cubic rim trace

If the true strong Euler equation has forced the normalizable
radial coefficient R_t(0,φ)=0, the smooth periodic radial derivative
itself has a uniform first-order zero. Real radial FTC and the
already derived quadratic primitive bound give |R|≤m t²,
and integrating once more gives |h|≤m t³. Thus the reconstructed
primitive is an actual member of the original finite physical graph
class, not merely the strong limit of such graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_inverse_radial_quadratic_bound {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|R (t,φ)|≤m*t^2 := by
  have P:= (smooth_compact_chart_partials_contDiff CR).1
  have Q:CirclePeriodicGraph (compactChartGraph (compactChartPartialR R)):=
    fun t φ=>regular_radial_partial_periodic S.radialSmooth S.radialPeriodic t φ
  obtain ⟨m,M,H⟩:=actual_regular_primitive_quadratic_rim_bound P Q Z
  refine ⟨m,M,?_⟩
  intro t T φ
  have C:Continuous (fun s:ℝ=>compactChartPartialR R (s,φ)):=P.continuous.comp (continuous_id.prodMk continuous_const)
  have E:(∫s in 0..t,compactChartPartialR R (s,φ))=R (t,φ)-R (0,φ):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>actual_chart_radial_hasDerivAt S.radialSmooth s φ)
      (C.intervalIntegrable _ _)
  rw [actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep φ,sub_zero] at E
  have B:=H t T φ
  rw [show anchoredRegularPhysicalPrimitive (compactChartPartialR R) t φ=R (t,φ) from E] at B
  exact B

theorem actual_regular_inverse_primitive_cubic_trace {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|anchoredRegularPhysicalPrimitive R t φ|≤m*t^3 := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_radial_quadratic_bound S CR Z
  refine ⟨m,M,?_⟩
  intro t T φ
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=m*t^2)
    (f:=fun s:ℝ=>R (s,φ)) (fun s X=>by
      rw [uIoc_of_le T.1] at X
      rw [Real.norm_eq_abs]
      exact (H s ⟨X.1.le,X.2.trans T.2⟩ φ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X.1.le X.2 2) M))
  unfold anchoredRegularPhysicalPrimitive
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at I
  exact I.trans_eq (by ring)

theorem actual_regular_inverse_primitive_graph_derivatives {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A):
    measuredGraphR (anchoredRegularPhysicalPrimitive R)=ᵐ[diskMeasure] R ∧
    measuredGraphA (anchoredRegularPhysicalPrimitive R)=ᵐ[diskMeasure] A := by
  constructor
  · exact ae_of_all _ fun x=>(anchored_regular_primitive_radial S.radialSmooth.continuous x.1 x.2).deriv
  · filter_upwards [ae_actual_depth] with x T
    exact (regular_inverse_model_primitive_angular S (Ioo_subset_Icc_self T) x.2).deriv

theorem actual_regular_inverse_primitive_graph_jets {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A):
    InteriorGraphJets (anchoredRegularPhysicalPrimitive R) := by
  have C:=S.radialSmooth.continuous
  constructor
  · intro t T φ;exact (anchored_regular_primitive_radial C t φ).differentiableAt
  · intro t T φ;exact (regular_inverse_model_primitive_angular S (Ioo_subset_Icc_self T) φ).differentiableAt
  · intro t T φ
    apply (actual_chart_radial_hasDerivAt S.radialSmooth t φ).differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>(anchored_regular_primitive_radial C x φ).deriv
  · intro t T φ
    apply (actual_chart_radial_hasDerivAt S.angularSmooth t φ).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (regular_inverse_model_primitive_angular S (Ioo_subset_Icc_self X) φ).deriv
  · intro t T φ
    apply (actual_chart_angular_hasDerivAt S.radialSmooth t φ).differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun η=>(anchored_regular_primitive_radial C t η).deriv
  · intro t T φ
    apply (actual_chart_angular_hasDerivAt S.angularSmooth t φ).differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun η=>(regular_inverse_model_primitive_angular S (Ioo_subset_Icc_self T) η).deriv

theorem actual_regular_inverse_primitive_physical_graph {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    PhysicalFiniteGraph (anchoredRegularPhysicalPrimitive R) := by
  obtain ⟨E,F⟩:=actual_regular_inverse_primitive_graph_derivatives S
  refine ⟨actual_regular_inverse_primitive_graph_jets S,
    (anchored_regular_primitive_continuous S.radialSmooth.continuous).measurable,
    S.radialSmooth.continuous.measurable.aemeasurable.congr E.symm,
    S.angularSmooth.continuous.measurable.aemeasurable.congr F.symm,?_,
    actual_regular_inverse_primitive_cubic_trace S CR Z⟩
  have J:=((actual_regular_inverse_weighted_radial_energy S.radialRep).add
    (actual_regular_inverse_weighted_angular_energy S.angularRep)).div_const 2
  apply J.congr
  filter_upwards [E,F] with x X Y
  unfold fullQuad quadratic
  rw [X,Y]
  rfl

theorem actual_regular_inverse_primitive_gradient_exact {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    diskEnergyVector (actual_regular_inverse_primitive_physical_graph S CR Z)=u := by
  let G:=actual_regular_inverse_primitive_physical_graph S CR Z
  obtain ⟨E,F⟩:=actual_regular_inverse_primitive_graph_derivatives S
  have XR:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR (anchoredRegularPhysicalPrimitive R):=(physical_weighted_R_memLp G).coeFn_toLp
  have XA:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA (anchoredRegularPhysicalPrimitive R):=(physical_weighted_A_memLp G).coeFn_toLp
  apply PiLp.ext
  intro i
  fin_cases i
  · apply Lp.ext
    filter_upwards [XR,E,S.radialRep,ae_actual_depth] with x X Y V T
    change diskEnergyVector G 0 x=u 0 x
    rw [X];unfold physicalWeightedR;rw [Y,←V]
    unfold weakPhysicalUnweightedRadial
    have N:sqrt (radialWeight x.1)≠0:=(sqrt_pos.mpr (div_pos (ang_pos T) (sq_pos_of_pos T.1))).ne'
    rw [←mul_div_assoc,mul_comm (sqrt (radialWeight x.1))]
    exact mul_div_cancel_right₀ _ N
  · apply Lp.ext
    filter_upwards [XA,F,S.angularRep,ae_actual_depth] with x X Y V T
    change diskEnergyVector G 1 x=u 1 x
    rw [X];unfold physicalWeightedA;rw [Y,←V]
    unfold weakPhysicalUnweightedAngular
    have N:sqrt (angularWeight x.1)≠0:=(sqrt_pos.mpr (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T)))).ne'
    rw [←mul_div_assoc,mul_comm (sqrt (angularWeight x.1))]
    exact mul_div_cancel_right₀ _ N

#print axioms actual_regular_inverse_primitive_gradient_exact
end AdS4CFT3.DiskQES.Angular
