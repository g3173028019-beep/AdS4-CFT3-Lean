import AdS4CFT3.DiskQESAngularRegularInversePhysicalHeight
import AdS4CFT3.DiskQESAngularRegularOptimalInversePrimalAttainment
import AdS4CFT3.DiskQESAngularExactQESDirectCutoffMinimum

/-! # Direct physical-z entropy of the reconstructed regular optimum

The regular compatible inverse has true classical graph derivatives,
measured anchored height equal to the canonical weak height, and a
quadratic rim trace. This is enough for the actual direct physical-z
cutoff theorem, with no ordered smoothing/regulator limit required.
The true area integrates the actual representatives on
z=R t exp(h)≥δ. At an exact weak stationary optimum it attains the
dual entropy including the vacuum finite part −2π/ε.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_inverse_primitive_half_trace {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|anchoredRegularPhysicalPrimitive R t φ|≤m*t*sqrt t := by
  obtain ⟨m,M,H⟩:=regular_inverse_model_quadratic_rim_bound S
  refine ⟨m,M,?_⟩
  intro t T φ
  have B:t≤sqrt t:=by
    apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
    rw [sq_sqrt T.1]
    nlinarith only [mul_nonneg T.1 (sub_nonneg.mpr T.2)]
  have Q:t^2≤t*sqrt t:=by rw [pow_two];exact mul_le_mul_of_nonneg_left B T.1
  exact (H t T φ).trans (by nlinarith only [mul_le_mul_of_nonneg_left Q M])

theorem actual_regular_inverse_physical_area_representatives {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (p : ℝ) (g : ℝ×ℝ→ℝ):
    fullPhysicalArea p g R A=fullPhysicalArea p g (weakUnweightedR u) (weakUnweightedA u) := by
  have X:weakUnweightedR u=ᵐ[diskMeasure] R:=S.radialRep
  have Y:weakUnweightedA u=ᵐ[diskMeasure] A:=S.angularRep
  unfold fullPhysicalArea
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae X,ae_restrict_of_ae Y] with x B C
  rw [B,C]

theorem actual_regular_inverse_direct_physical_entropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    (V : u∈periodicPhysicalClosure H P):
    Tendsto (fun p=>fullPhysicalArea p (fun x=>anchoredRegularPhysicalPrimitive R x.1 x.2) R A/eps-
      2*π/(p*eps)+actualAffineStateEntropy F (periodicHeightOperator H P ⟨u,V⟩))
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) ⟨u,V⟩ eps)) := by
  obtain ⟨m,M,B⟩:=actual_regular_inverse_primitive_half_trace S
  have L:=actual_exact_weak_state_direct_cutoff_limit H P (actualAffineStateEntropy F) ⟨u,V⟩
    (anchored_regular_primitive_continuous S.radialSmooth.continuous).measurable M B eps
  apply L.congr
  intro p
  unfold exactStateDirectRegulatedEntropy
  rw [actual_regular_inverse_physical_area_representatives S p]

theorem actual_regular_inverse_optimal_direct_entropy_value {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A):
    ∃V:actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P,
      Tendsto (fun p=>fullPhysicalArea p (fun x=>anchoredRegularPhysicalPrimitive R x.1 x.2) R A/eps-
        2*π/(p*eps)+actualAffineStateEntropy F (periodicHeightOperator H P ⟨actualWeakDualInverseGradient j D G,V⟩))
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps-actualWeakAreaDualCost j/eps)) := by
  let u:=actualWeakDualInverseGradient j D G
  have S:RegularInversePhysicalSlopeModel u R A:=
    ⟨CR.of_le (by decide),CA.of_le (by decide),PR,PA,
      fun t T φ=>actual_regular_optimal_inverse_curl_zero_closed H P F eps j J M D G CR CA PR PA RR RA T φ,RR,RA⟩
  have V:=regular_compatible_inverse_mem_periodic_physical_closure H P S
  refine ⟨V,?_⟩
  have B:=actual_regular_inverse_direct_physical_entropy H P F eps S V
  have Z:actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) ⟨u,V⟩ eps= -actualWeakAreaDualCost j/eps:=
    (actual_weak_dual_inverse_physical_entropy_minimum H P F E j J D G V).1
  rw [Z] at B
  simpa only [sub_eq_add_neg,neg_div] using B

#print axioms actual_regular_inverse_optimal_direct_entropy_value
end AdS4CFT3.DiskQES.Angular
