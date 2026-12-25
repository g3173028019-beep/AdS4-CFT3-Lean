import AdS4CFT3.DiskQESAngularAffineDualStateConvexity

/-!
# Exact dual cost continuity when a measured current is scaled up to saturation

For any actual admissible measured current j the
scaled currents s·j, 0≤s≤1, remain admissible; their
true dual density is continuous in s even at the
physical saturation boundary. The actual integrable
quadratic density of j dominates the entire family.
Hence the true complementary-area cost converges
to B(j) as s increases to one. This is the measured
limit needed to treat critical independent sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_scaled_current_admissible {j : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    PhysicalDualCurrentAdmissible (s • j) := by
  filter_upwards [J,Lp.coeFn_smul s (j 0),Lp.coeFn_smul s (j 1)] with x A R T
  change x.1^2*(((s • j 0:DiskGradientL2) x)^2+((s • j 1:DiskGradientL2) x)^2)≤1
  rw [R,T,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow]
  have B:s^2≤1:=pow_le_one₀ S0 S1
  calc
    _=s^2*(x.1^2*((j 0 x)^2+(j 1 x)^2)):=by ring
    _≤s^2*1:=mul_le_mul_of_nonneg_left A (sq_nonneg _)
    _≤1:=by simpa using B

theorem actual_affine_dual_scaled_amplitude_certificate {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    {eps : ℝ} {j : DiskEnergyHilbert}
    (J : PhysicalAffineQESDualCertificate H P F eps j) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    PhysicalAffineQESDualCertificate H P F (s*eps) (s • j) := by
  refine ⟨actual_dual_scaled_current_admissible J.1 S0 S1,?_⟩
  intro u
  rw [real_inner_smul_left]
  linear_combination s*(J.2 u)

def actualDualScaledDensity (j : DiskEnergyHilbert) (s : ℝ) (x : ℝ×ℝ):ℝ:=
  exactAreaDualDensity x.1 (s*j 0 x) (s*j 1 x)

theorem actual_dual_scaled_density_ae (j : DiskEnergyHilbert) (s : ℝ):
    actualDualScaledDensity j s=ᵐ[diskMeasure] actualWeakAreaDualDensity (s • j) := by
  filter_upwards [Lp.coeFn_smul s (j 0),Lp.coeFn_smul s (j 1)] with x R T
  unfold actualDualScaledDensity actualWeakAreaDualDensity
  change _=exactAreaDualDensity x.1 ((s • j 0:DiskGradientL2) x) ((s • j 1:DiskGradientL2) x)
  rw [R,T,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]

theorem actual_dual_scaled_density_dominated {j : DiskEnergyHilbert} (J : PhysicalDualCurrentAdmissible j):
    ∀ᵐx ∂diskMeasure,∀s∈Icc (0:ℝ) 1,‖actualDualScaledDensity j s x‖≤(j 0 x)^2+(j 1 x)^2 := by
  filter_upwards [J,ae_actual_depth] with x A T
  intro s S
  have B:s^2≤1:=pow_le_one₀ S.1 S.2
  have C:x.1^2*((s*j 0 x)^2+(s*j 1 x)^2)≤1:=by
    calc
      _=s^2*(x.1^2*((j 0 x)^2+(j 1 x)^2)):=by ring
      _≤s^2*1:=mul_le_mul_of_nonneg_left A (sq_nonneg _)
      _≤1:=by simpa using B
  unfold actualDualScaledDensity
  rw [Real.norm_of_nonneg (actual_area_fenchel_dual_nonneg T.1 C)]
  apply (actual_area_fenchel_dual_bound T.1 C).trans
  rw [show (s*j 0 x)^2+(s*j 1 x)^2=s^2*((j 0 x)^2+(j 1 x)^2) by ring]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right B (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem actual_dual_scaled_cost_continuity {j : DiskEnergyHilbert} (J : PhysicalDualCurrentAdmissible j):
    ContinuousWithinAt (fun s:ℝ=>actualWeakAreaDualCost (s • j)) (Icc (0:ℝ) 1) 1 := by
  let f:=fun s:ℝ=>actualDualScaledDensity j s
  let b:=fun x:ℝ×ℝ=>(j 0 x)^2+(j 1 x)^2
  have I:Integrable b diskMeasure:=((Lp.memLp (j 0)).integrable_sq).add ((Lp.memLp (j 1)).integrable_sq)
  have FM:∀ᶠs:ℝ in 𝓝[Icc (0:ℝ) 1] 1,AEStronglyMeasurable (f s) diskMeasure:=
    Eventually.of_forall fun s=>(actual_weak_area_dual_density_measurable (s • j)).congr
      (actual_dual_scaled_density_ae j s).symm
  have FB:∀ᶠs:ℝ in 𝓝[Icc (0:ℝ) 1] 1,∀ᵐx ∂diskMeasure,‖f s x‖≤b x:=by
    filter_upwards [self_mem_nhdsWithin] with s S
    filter_upwards [actual_dual_scaled_density_dominated J] with x X
    exact X s S
  have L:∀ᵐx ∂diskMeasure,Tendsto (fun s=>f s x) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (f 1 x)):=by
    apply ae_of_all;intro x
    have C:Continuous (fun s:ℝ=>f s x):=by unfold f actualDualScaledDensity exactAreaDualDensity;fun_prop
    exact C.continuousAt.continuousWithinAt.tendsto
  have D:=tendsto_integral_filter_of_dominated_convergence b FM FB I L
  have A:(fun s:ℝ=>∫x,f s x ∂diskMeasure)=(fun s:ℝ=>actualWeakAreaDualCost (s • j)):=by
    funext s
    exact integral_congr_ae (actual_dual_scaled_density_ae j s)
  rw [A] at D
  rw [congrFun A 1] at D
  exact D

#print axioms actual_dual_scaled_cost_continuity
end AdS4CFT3.DiskQES.Angular
