import AdS4CFT3.DiskQESAngularRadialLocalCapacityObstruction
import AdS4CFT3.DiskQESAngularContinuousRadialCriticalNoPrimal

/-!
# Full sharp radial source capacity without differentiability of F

Pointwise supercriticality at any interior depth
persists on a small strip by actual radial current
continuity. The localized derivative probe then
excludes every feasible full measured dual current.
Together with the critical nonattainment argument
from differentiability of saturation itself, this
removes the extra assumption that the radial source
F is differentiable anywhere. Any prescribed
interior-continuous L² radial source has the exact
weak primal existence and boundedness thresholds
determined by its true peak saturation.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_pointwise_supercritical_no_dual_of_radial_work_match {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (Gforce : DiskGradientL2)
    (Match : ∀q : ℝ→ℝ,∀V:PhysicalFiniteGraph (radialCompactDerivativeGraph q),
      let v:periodicPhysicalClosure H P:=⟨diskEnergyVector V,periodic_gradient_mem H P V (radial_compact_derivative_graph_periodic q)⟩
      inner ℝ Gforce (periodicHeightOperator H P v)=inner ℝ (generalRadialDiskForce S) (periodicHeightOperator H P v))
    (eps : ℝ)
    {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (Z : 1<radialActualSaturation eps F a):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P Gforce eps k := by
  let j:=radialAffineStateCurrent eps F
  let p:=radialWeight
  let σ:ℝ:=if 0≤j a then 1 else -1
  have P0:0<p a:=div_pos (ang_pos A) (sq_pos_of_pos A.1)
  have B0:σ^2=1:=by unfold σ;split <;> norm_num
  have B1:σ*j a=|j a|:=by
    unfold σ
    split
    · rw [one_mul,abs_of_nonneg ‹0≤j a›]
    · rw [neg_one_mul,abs_of_nonpos (le_of_not_ge ‹¬0≤j a›)]
  have Q:(sqrt (p a))^2<(a*|j a|)^2:=by
    have Z1:1<a^2*(j a)^2/p a:=Z
    have G:1*p a<a^2*(j a)^2:=(lt_div_iff₀ P0).mp Z1
    rw [sq_sqrt P0.le,mul_pow,sq_abs]
    simpa only [one_mul] using G
  have W:sqrt (p a)<σ*a*j a:=by
    have V: sqrt (p a)<a*|j a|:=(sq_lt_sq₀ (sqrt_nonneg _) (mul_nonneg A.1.le (abs_nonneg _))).mp Q
    rw [←B1] at V
    simpa only [mul_assoc,mul_left_comm,mul_comm] using V
  have J:ContinuousAt j a:=(general_radial_current_derivative S eps A).continuousAt
  have K:ContinuousAt p a:=(radial_weight_diff A).continuousAt
  have C:ContinuousAt (fun t:ℝ=>σ*t*j t-sqrt (p t)) a:=
    ((continuous_const.continuousAt.mul continuous_id.continuousAt).mul J).sub
      (continuous_sqrt.continuousAt.comp K)
  have T0:∀ᶠt in 𝓝 a,0<σ*t*j t-sqrt (p t):=
    C.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr W))
  have T1:∀ᶠt in 𝓝 a,t∈Ioo (0:ℝ) 1:=Ioo_mem_nhds A.1 A.2
  obtain ⟨r,R,L⟩:=Metric.mem_nhds_iff.mp (T0.and T1)
  let b:=r/2
  have B:0<b:=by unfold b; positivity
  have B2:b<r:=by unfold b;linarith only [R]
  have C0:a-b∈Ioo (0:ℝ) 1:=by
    have P:dist (a-b) a<r:=by rw [Real.dist_eq,show a-b-a=-b by ring,abs_neg,abs_of_pos B];exact B2
    exact (L P).2
  have C1:a+b∈Ioo (0:ℝ) 1:=by
    have P:dist (a+b) a<r:=by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos B];exact B2
    exact (L P).2
  apply actual_radial_local_capacity_no_dual_of_radial_work_match H P S Gforce Match eps B C0.1 C1.2 B0
  intro t T
  have U:dist t a<r:=by
    rw [Real.dist_eq]
    exact (abs_lt.mpr ⟨by linarith only [T.1],by linarith only [T.2]⟩ : |t-a|<b).trans B2
  exact sub_pos.mp (L U).1

theorem actual_radial_pointwise_supercritical_no_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (Z : 1<radialActualSaturation eps F a):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k :=
  actual_radial_pointwise_supercritical_no_dual_of_radial_work_match H P S (generalRadialDiskForce S)
    (fun _ _=>rfl) eps A Z

theorem actual_radial_feasible_dual_iff_peak_nonsupercritical {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    (∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k)↔
      radialStatePeakSaturation eps F≤1 := by
  constructor
  · intro K
    by_contra! B
    obtain ⟨a,A,_,Z⟩:=positive_radial_peak_interior S eps (zero_lt_one.trans B)
    exact actual_radial_pointwise_supercritical_no_dual H P S eps A (Z ▸ B) K
  · intro B
    obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
    refine ⟨_,general_radial_current_certificate H P S eps ?_⟩
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans (Z ▸ B))

theorem actual_continuous_radial_qes_exists_iff_peak_subcritical {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps):
    (∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0)↔
      radialStatePeakSaturation eps F<1 := by
  constructor
  · rintro ⟨u,U⟩
    have K:=actual_exact_affine_qes_current_certificate H P (generalRadialDiskForce S) E.ne' u U
    have B:radialStatePeakSaturation eps F≤1:=(actual_radial_feasible_dual_iff_peak_nonsupercritical H P S eps).mp ⟨_,K⟩
    by_contra! C
    have Z:=le_antisymm B C
    obtain ⟨a,A,M,R⟩:=positive_radial_peak_interior S eps (by rw [Z];norm_num)
    exact actual_continuous_radial_critical_no_primal H P S E A M (R.symm.trans Z) ⟨u,U⟩
  · intro B
    obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
    have G:∀t∈Ioo (0:ℝ) 1,0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
      intro t T
      change 0<1-radialActualSaturation eps F t
      exact sub_pos.mpr ((M (Ioo_subset_Icc_self T)).trans_lt (Z ▸ B))
    exact ExistsUnique.exists (actual_radial_pointwise_subcritical_qes_exists_unique H P S E G)

theorem actual_continuous_radial_entropy_bddBelow_iff_peak_nonsupercritical {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps):
    BddBelow (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (generalRadialDiskForce S)) u eps))↔
      radialStatePeakSaturation eps F≤1 :=
  (actual_affine_generalized_entropy_bddBelow_iff_feasible_dual H P _ E).trans
    (actual_radial_feasible_dual_iff_peak_nonsupercritical H P S eps)

#print axioms actual_continuous_radial_qes_exists_iff_peak_subcritical
#print axioms actual_continuous_radial_entropy_bddBelow_iff_peak_nonsupercritical
end AdS4CFT3.DiskQES.Angular
