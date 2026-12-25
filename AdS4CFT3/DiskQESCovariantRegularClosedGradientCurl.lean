import AdS4CFT3.DiskQESAngularRegularInverseCurlClosedChart

/-! # Actual regular representative of the completed periodic gradient is curl free

The completed physical periodic gradient is orthogonal to
every genuine compact divergence-free stream current. Thus
its regular representative must satisfy the actual weak
curl identity. A compact squared-curl test and the full
periodic Green formula give the classical curl equation,
which extends by representative smoothness and periodicity
to both endpoints. Unlike the old static optimal-inverse
result, no spatial dual minimization is used.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

set_option maxHeartbeats 550000 in
theorem actual_closed_periodic_gradient_weak_curl {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    (∫x,weakPhysicalUnweightedRadial u.1 x*compactChartPartialA ψ x-
      weakPhysicalUnweightedAngular u.1 x*compactChartPartialR ψ x ∂diskMeasure)=0 := by
  let K:=actual_compact_stream_current_data C Q A L B R O S
  let w:=compactPhysicalDualCurrent K
  have V:w∈(periodicPhysicalClosure H P)ᗮ:=actual_compact_divergence_free_current_orthogonal H P K (actual_compact_stream_divergence_zero C)
  have Z:inner ℝ u.1 w=0:=by
    rw [real_inner_comm];exact ((periodicPhysicalClosure H P).mem_orthogonal' w).mp V u.1 u.2
  have E:=actual_physical_stream_current_inner_pair K u.1
  exact E.symm.trans Z

theorem actual_regular_closed_gradient_curl_interior {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial u.1=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular u.1=ᵐ[diskMeasure] A)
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
    unfold ψ;rw [b.zero_of_le_dist V,zero_mul]
  have A0:0<t-2*r:=by linarith only [R1,R0]
  have A1:t-2*r<t-r:=by linarith only [R0]
  have B0:t+2*r<1:=by linarith only [R2,R0]
  have B1:t+r<t+2*r:=by linarith only [R0]
  have O:t-2*r<t+2*r:=by linarith only [R0]
  have Z:=actual_closed_periodic_gradient_weak_curl H P u Cψ Pψ A0 A1 B0 B1 O S
  have V:(∫x,weakPhysicalUnweightedRadial u.1 x*compactChartPartialA ψ x-
        weakPhysicalUnweightedAngular u.1 x*compactChartPartialR ψ x ∂diskMeasure)=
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

theorem actual_regular_closed_gradient_curl_closed {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial u.1=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular u.1=ᵐ[diskMeasure] A)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    classicalPhysicalInverseCurl R A (t,φ)=0 := by
  let f:=classicalPhysicalInverseCurl R A
  have C:Continuous f:=(classical_physical_inverse_curl_contDiff CR CA).continuous
  have Q:CirclePeriodicGraph (compactChartGraph f):=classical_physical_inverse_curl_periodic CR CA PR PA
  have Z:∀s∈Ioo (0:ℝ) 1,∀η∈Icc (0:ℝ) (2*π),f (s,η)=0:=by
    intro s S η I
    have K:IsClosed {η:ℝ | f (s,η)=0}:=isClosed_eq (C.comp (continuous_const.prodMk continuous_id)) continuous_const
    have L:Ioo (0:ℝ) (2*π)⊆{η:ℝ | f (s,η)=0}:=by
      intro θ W
      exact actual_regular_closed_gradient_curl_interior H P u CR CA PR PA RR RA S W
    have E:closure (Ioo (0:ℝ) (2*π))⊆{η:ℝ | f (s,η)=0}:=closure_minimal L K
    rw [closure_Ioo (ne_of_lt (show 0<2*π by positivity))] at E
    exact E I
  have V:∀η∈Icc (0:ℝ) (2*π),f (t,η)=0:=by
    intro η I
    have K:IsClosed {s:ℝ | f (s,η)=0}:=isClosed_eq (C.comp (continuous_id.prodMk continuous_const)) continuous_const
    have L:Ioo (0:ℝ) 1⊆{s:ℝ | f (s,η)=0}:=fun s S=>Z s S η I
    have E:closure (Ioo (0:ℝ) 1)⊆{s:ℝ | f (s,η)=0}:=closure_minimal L K
    rw [closure_Ioo zero_ne_one] at E
    exact E T
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  have Q0:Function.Periodic (fun η:ℝ=>f (t,η)) (2*π):=fun η=>Q t η
  have Z0:f (t,φ+n • (2*π))=f (t,φ):=(Q0.zsmul n) φ
  exact Z0.symm.trans (V _ N0)

#print axioms actual_regular_closed_gradient_curl_closed
end AdS4CFT3.DiskQES.Covariant
