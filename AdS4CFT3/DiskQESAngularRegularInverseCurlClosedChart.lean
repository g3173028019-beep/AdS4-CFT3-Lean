import AdS4CFT3.DiskQESAngularRegularOptimalInverseCurlZero

/-!
# Classical curl-free regular optimal inverse on the closed physical periodic chart

The true curl vanishes at all interior depths and
angles from the weak squared-curl test. Continuity
extends this to the endpoints of the radial/angle
chart, and actual periodicity extends the angular
identity to every real angular representative.
These endpoint identities enable the anchored
radial primitive without an unproved seam condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_optimal_inverse_curl_zero_closed {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A)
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
      exact actual_regular_optimal_inverse_curl_zero_interior H P F eps j J M D G CR CA PR PA RR RA S W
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

#print axioms actual_regular_optimal_inverse_curl_zero_closed
end AdS4CFT3.DiskQES.Angular
