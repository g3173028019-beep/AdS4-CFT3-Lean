import AdS4CFT3.DiskQESAngularRegularInverseCurlGreen
import AdS4CFT3.DiskQESAngularContinuousDiskAEZero

/-!
# Pointwise curl-free regular optimal inverse from actual weak stream tests

Suppose a uniformly subcritical optimal physical dual
current has true C³ periodic chart representatives of
its two unweighted inverse components. The previously
proved all-stream weak identity, tested with a smooth
radial cutoff times the classical curl itself, gives
the integral of cutoff times curl squared equal to
zero. Genuine positive-measure neighborhoods then
force pointwise curl zero on the physical chart.
This derives compatibility from actual dual optimality
for this regular class, rather than imposing it or
assuming an abstract orthogonal-direction density.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem classical_physical_inverse_curl_contDiff {R A : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A):
    ContDiff ℝ 2 (classicalPhysicalInverseCurl R A) := by
  have R0:ContDiff ℝ 2 (fderiv ℝ R):=CR.fderiv_right (m:=2) (by decide)
  have A0:ContDiff ℝ 2 (fderiv ℝ A):=CA.fderiv_right (m:=2) (by decide)
  unfold classicalPhysicalInverseCurl compactChartPartialR compactChartPartialA
  exact (A0.clm_apply contDiff_const).sub (R0.clm_apply contDiff_const)

theorem classical_physical_inverse_curl_periodic {R A : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A)):
    CirclePeriodicGraph (compactChartGraph (classicalPhysicalInverseCurl R A)) := by
  intro t φ
  change compactChartPartialR A (t,φ+2*π)-compactChartPartialA R (t,φ+2*π)=
    compactChartPartialR A (t,φ)-compactChartPartialA R (t,φ)
  rw [←compact_chart_radial_eq (CA.of_le (by decide)),←compact_chart_radial_eq (CA.of_le (by decide)),
    ←compact_chart_angular_eq (CR.of_le (by decide)),←compact_chart_angular_eq (CR.of_le (by decide)),
    smooth_compact_graph_radial_periodic PA,smooth_compact_graph_angular_periodic (CR.of_le (by decide)) PR]

theorem actual_regular_optimal_inverse_curl_zero_interior {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (Q : φ∈Ioo (0:ℝ) (2*π)):
    classicalPhysicalInverseCurl R A (t,φ)=0 := by
  let r:=min t (1-t)/4
  have R0:0<r:=div_pos (lt_min T.1 (sub_pos.mpr T.2)) (by norm_num)
  have R1:4*r≤t:=by unfold r;have B:=min_le_left t (1-t);linarith only [B]
  have R2:4*r≤1-t:=by unfold r;have B:=min_le_right t (1-t);linarith only [B]
  let b:ContDiffBump t:=⟨r/2,r,by positivity,by linarith only [R0]⟩
  let f:=classicalPhysicalInverseCurl R A
  let ψ:=fun x:ℝ×ℝ=>b x.1*f x
  have CF:ContDiff ℝ 2 f:=classical_physical_inverse_curl_contDiff CR CA
  have PF:CirclePeriodicGraph (compactChartGraph f):=classical_physical_inverse_curl_periodic CR CA PR PA
  have Cψ:ContDiff ℝ 2 ψ:=(b.contDiff.comp contDiff_fst).mul CF
  have Pψ:CirclePeriodicGraph (compactChartGraph ψ):=by
    intro u v
    change b u*f (u,v+2*π)=b u*f (u,v)
    rw [show f (u,v+2*π)=f (u,v) from PF u v]
  have S:∀x:ℝ×ℝ,x.1∉Icc (t-r) (t+r)→ψ x=0:=by
    intro x X
    have V:r≤dist x.1 t:=by
      rw [Real.dist_eq]
      by_contra! B
      exact X ⟨by linarith only [(abs_lt.mp B).1],by linarith only [(abs_lt.mp B).2]⟩
    unfold ψ
    rw [b.zero_of_le_dist V,zero_mul]
  have A0:0<t-2*r:=by linarith only [R1,R0]
  have A1:t-2*r<t-r:=by linarith only [R0]
  have B0:t+2*r<1:=by linarith only [R2,R0]
  have B1:t+r<t+2*r:=by linarith only [R0]
  have O:t-2*r<t+2*r:=by linarith only [R0]
  have Z:=actual_optimal_dual_inverse_weak_curl_free H P F eps j J M D G Cψ Pψ A0 A1 B0 B1 O S
  dsimp only at Z
  have V:(∫x,weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G) x*compactChartPartialA ψ x-
        weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G) x*compactChartPartialR ψ x ∂diskMeasure)=
      ∫x,R x*compactChartPartialA ψ x-A x*compactChartPartialR ψ x ∂diskMeasure:=by
    apply integral_congr_ae
    filter_upwards [RR,RA] with x U W
    rw [U,W]
  rw [V] at Z
  have E:(∫x,R x*compactChartPartialA ψ x-A x*compactChartPartialR ψ x ∂diskMeasure)=
      ∫x,f x*ψ x ∂diskMeasure:=
    actual_regular_inverse_curl_green_full (CR.of_le (by decide)) (CA.of_le (by decide)) (Cψ.of_le (by decide))
      PR Pψ (fun φ=>S (0,φ) (fun X=>not_le_of_gt (by linarith only [A0,A1]) X.1))
      (fun φ=>S (1,φ) (fun X=>not_le_of_gt (by linarith only [B0,B1]) X.2))
  rw [E] at Z
  let v:=fun x:ℝ×ℝ=>b x.1*(f x)^2
  have V0:Continuous v:=((show ContDiff ℝ 1 b from b.contDiff).continuous.comp continuous_fst).mul (CF.continuous.pow 2)
  have I:Integrable v diskMeasure:=(actual_prescribed_continuous_source_disk_memLp V0).integrable (by norm_num)
  have Z0:(∫x,v x ∂diskMeasure)=0:=by
    apply Eq.trans _ Z
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold v ψ;ring
  have N:0≤ᵐ[diskMeasure] v:=ae_of_all _ fun x=>mul_nonneg b.nonneg (sq_nonneg _)
  have VZ:v=ᵐ[diskMeasure] 0:=(integral_eq_zero_iff_of_nonneg_ae N I).mp Z0
  have X:=actual_continuous_disk_ae_zero_interior V0 VZ (x:=(t,φ)) T Q
  change b t*(f (t,φ))^2=0 at X
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0≤r/2;positivity)),one_mul] at X
  exact sq_eq_zero_iff.mp X

#print axioms actual_regular_optimal_inverse_curl_zero_interior
end AdS4CFT3.DiskQES.Angular
