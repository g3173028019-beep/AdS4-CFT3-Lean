import AdS4CFT3.DiskQESAngularActualDualConvexMix
import AdS4CFT3.DiskQESAngularWeakDualLineFirstVariation

/-!
# Exact one-sided derivative of physical dual cost from an attained primal

For the actual normalized current j of any L² physical
gradient u, every admissible measured k defines a
one-sided feasible current segment. Its exact dual-cost
right derivative at j is ⟨k−j,u⟩. Pointwise positive
gap of j suffices; no uniform subcritical margin is
required. Indeed the Fenchel supporting derivative
bounds each positive secant below, while convexity
bounds it above by the full endpoint secant. Both
bounds are genuinely integrable, so dominated
convergence applies even where the normalized
physical current approaches saturation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalDualSegmentDensity (j k : DiskEnergyHilbert) (s : ℝ) (x : ℝ×ℝ):ℝ:=
  exactAreaDualDensity x.1 (j 0 x+s*(k 0 x-j 0 x)) (j 1 x+s*(k 1 x-j 1 x))

theorem physical_dual_segment_density_ae (j k : DiskEnergyHilbert) (s : ℝ):
    physicalDualSegmentDensity j k s=ᵐ[diskMeasure] actualWeakAreaDualDensity (physicalDualBlend j k s) := by
  filter_upwards [physical_dual_blend_representative j k s 0,physical_dual_blend_representative j k s 1] with x R A
  unfold physicalDualSegmentDensity actualWeakAreaDualDensity
  rw [R,A]
  congr 1 <;> ring

theorem physical_dual_segment_density_zero (j k : DiskEnergyHilbert):
    physicalDualSegmentDensity j k 0=actualWeakAreaDualDensity j := by
  funext x
  unfold physicalDualSegmentDensity actualWeakAreaDualDensity
  simp only [zero_mul,add_zero]

theorem physical_dual_segment_density_integrable {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k) {s : ℝ}
    (S0 : 0≤s) (S1 : s≤1):
    Integrable (physicalDualSegmentDensity j k s) diskMeasure :=
  (actual_weak_area_dual_density_integrable _ (actual_physical_dual_blend_admissible J K S0 S1)).congr
    (physical_dual_segment_density_ae j k s).symm

def physicalDualSegmentWork (j k u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  (k 0 x-j 0 x)*u 0 x+(k 1 x-j 1 x)*u 1 x

theorem physical_dual_segment_work_integrable (j k u : DiskEnergyHilbert):
    Integrable (physicalDualSegmentWork j k u) diskMeasure :=
  (((Lp.memLp (k 0)).sub (Lp.memLp (j 0))).integrable_mul (Lp.memLp (u 0))).add
    (((Lp.memLp (k 1)).sub (Lp.memLp (j 1))).integrable_mul (Lp.memLp (u 1)))

theorem physical_dual_segment_work_integral (j k u : DiskEnergyHilbert):
    (∫x,physicalDualSegmentWork j k u x ∂diskMeasure)=inner ℝ (k-j) u := by
  rw [actual_weak_energy_pair_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (k 0) (j 0),Lp.coeFn_sub (k 1) (j 1)] with x R A
  unfold physicalDualSegmentWork
  change _=((k 0-j 0:DiskGradientL2) x)*u 0 x+((k 1-j 1:DiskGradientL2) x)*u 1 x
  rw [R,A,Pi.sub_apply,Pi.sub_apply]

theorem attained_dual_segment_secant_bounds (u k : DiskEnergyHilbert) (K : PhysicalDualCurrentAdmissible k):
    let j:=exactWeakAreaForceVector u
    ∀ᵐx ∂diskMeasure,∀s∈Ioc (0:ℝ) 1,
      physicalDualSegmentWork j k u x≤
        (physicalDualSegmentDensity j k s x-actualWeakAreaDualDensity j x)/s ∧
      (physicalDualSegmentDensity j k s x-actualWeakAreaDualDensity j x)/s≤
        actualWeakAreaDualDensity k x-actualWeakAreaDualDensity j x := by
  let j:=exactWeakAreaForceVector u
  obtain ⟨R,A⟩:=actual_weak_area_force_vector_representatives u
  filter_upwards [R,A,actual_weak_area_force_vector_admissible u,K,ae_actual_depth] with x JR JA J K0 T
  intro s S
  have P:=actual_area_dual_convex_mix_gap S.1.le S.2 J K0
  have C:=actual_area_dual_convex_mix_density T.1 S.1.le S.2 J K0
  have E:=actual_area_current_fenchel_equality T.1 (u 0 x) (u 1 x)
  have EE:exactAreaPrimalDensity x.1 (u 0 x) (u 1 x)+exactAreaDualDensity x.1 (j 0 x) (j 1 x)=
      j 0 x*u 0 x+j 1 x*u 1 x:=by rw [JR,JA]; exact E
  have D:=actual_area_fenchel_inequality T.1 P.2 (u 0 x) (u 1 x)
  have X:j 0 x+s*(k 0 x-j 0 x)=(1-s)*j 0 x+s*k 0 x:=by ring
  have Y:j 1 x+s*(k 1 x-j 1 x)=(1-s)*j 1 x+s*k 1 x:=by ring
  unfold physicalDualSegmentDensity actualWeakAreaDualDensity physicalDualSegmentWork
  rw [X,Y]
  constructor
  · apply (le_div_iff₀ S.1).mpr
    nlinarith only [D,EE]
  · apply (div_le_iff₀ S.1).mpr
    nlinarith only [C]

theorem attained_dual_segment_pointwise_limit (u k : DiskEnergyHilbert):
    let j:=exactWeakAreaForceVector u
    ∀ᵐx ∂diskMeasure,Tendsto
      (fun s:ℝ=>(physicalDualSegmentDensity j k s x-actualWeakAreaDualDensity j x)/s)
      (𝓝[>] 0) (𝓝 (physicalDualSegmentWork j k u x)) := by
  let j:=exactWeakAreaForceVector u
  filter_upwards [actual_weak_area_force_inverse_component_ae u 0,actual_weak_area_force_inverse_component_ae u 1,
    actual_weak_area_force_gap_positive_ae u,ae_actual_depth] with x R A J T
  have G:0<1-x.1^2*((j 0 x+(0:ℝ)*(k 0 x-j 0 x))^2+(j 1 x+0*(k 1 x-j 1 x))^2):=by
    simpa only [zero_mul,add_zero,actualWeakDualGap,j] using J
  have D:=actual_area_dual_line_derivative T.1 (j 0 x) (j 1 x) (k 0 x-j 0 x) (k 1 x-j 1 x) 0 G
  have E:actualAreaDualLineForce x.1 (j 0 x) (j 1 x) (k 0 x-j 0 x) (k 1 x-j 1 x) 0=
      physicalDualSegmentWork j k u x:=by
    unfold actualAreaDualLineForce physicalDualSegmentWork
    simp only [zero_mul,add_zero]
    change _/(sqrt (actualWeakDualGap j x))=_
    rw [←R,←A]
    ring
  rw [E,hasDerivAt_iff_tendsto_slope_zero] at D
  simp only [zero_add] at D
  have M:𝓝[>] (0:ℝ)≤𝓝[≠] 0:=nhdsWithin_mono _ (by intro s S;exact ne_of_gt S)
  apply (D.mono_left M).congr
  intro s
  simp only [smul_eq_mul,div_eq_inv_mul]
  unfold physicalDualSegmentDensity actualWeakAreaDualDensity
  simp only [zero_mul,add_zero]
  rfl

theorem actual_attained_dual_segment_right_derivative (u k : DiskEnergyHilbert)
    (K : PhysicalDualCurrentAdmissible k):
    let j:=exactWeakAreaForceVector u
    Tendsto (fun s:ℝ=>(actualWeakAreaDualCost (physicalDualBlend j k s)-actualWeakAreaDualCost j)/s)
      (𝓝[>] 0) (𝓝 (inner ℝ (k-j) u)) := by
  let j:=exactWeakAreaForceVector u
  let f:=fun s:ℝ=>fun x:ℝ×ℝ=>(physicalDualSegmentDensity j k s x-actualWeakAreaDualDensity j x)/s
  let b:=fun x:ℝ×ℝ=>|physicalDualSegmentWork j k u x|+
    |actualWeakAreaDualDensity k x-actualWeakAreaDualDensity j x|
  have J:=actual_weak_area_force_vector_admissible u
  have I:=actual_weak_area_dual_density_integrable j J
  have IB:Integrable b diskMeasure:=(physical_dual_segment_work_integrable j k u).abs.add
    ((actual_weak_area_dual_density_integrable k K).sub I).abs
  have S:∀ᶠs:ℝ in 𝓝[>] 0,s∈Ioc (0:ℝ) 1:=Ioc_mem_nhdsGT (by norm_num)
  have FM:∀ᶠs:ℝ in 𝓝[>] 0,AEStronglyMeasurable (f s) diskMeasure:=by
    filter_upwards [S] with s X
    exact (((physical_dual_segment_density_integrable J K X.1.le X.2).sub I).div_const s).aestronglyMeasurable
  have FB:∀ᶠs:ℝ in 𝓝[>] 0,∀ᵐx ∂diskMeasure,‖f s x‖≤b x:=by
    filter_upwards [S] with s X
    filter_upwards [attained_dual_segment_secant_bounds u k K] with x W
    have A:physicalDualSegmentWork j k u x≤f s x:=(W s X).1
    have B:f s x≤actualWeakAreaDualDensity k x-actualWeakAreaDualDensity j x:=(W s X).2
    rw [Real.norm_eq_abs]
    unfold b
    apply abs_le.mpr
    exact ⟨by linarith only [A,neg_abs_le (physicalDualSegmentWork j k u x),abs_nonneg (actualWeakAreaDualDensity k x-actualWeakAreaDualDensity j x)],
      by linarith only [B,le_abs_self (actualWeakAreaDualDensity k x-actualWeakAreaDualDensity j x),abs_nonneg (physicalDualSegmentWork j k u x)]⟩
  have D:=tendsto_integral_filter_of_dominated_convergence b FM FB IB (attained_dual_segment_pointwise_limit u k)
  rw [physical_dual_segment_work_integral] at D
  apply D.congr'
  filter_upwards [S] with s X
  unfold f actualWeakAreaDualCost
  rw [integral_div,integral_sub (physical_dual_segment_density_integrable J K X.1.le X.2) I,
    integral_congr_ae (physical_dual_segment_density_ae j k s)]

#print axioms actual_attained_dual_segment_right_derivative
end AdS4CFT3.DiskQES.Angular
