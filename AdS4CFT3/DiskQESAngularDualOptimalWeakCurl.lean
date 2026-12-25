import AdS4CFT3.DiskQESAngularPhysicalStreamCurrentData

/-!
# True distributional curl-free identity of a uniformly subcritical optimal inverse field
The actual inverse gradient of a uniformly subcritical
dual minimizer pairs to zero with every genuine compact
interior C² periodic stream current. Unweighting both
physical components yields the literal physical chart
identity ∫(R ∂φψ−A ∂tψ)=0, the distributional inverse-
slope curl condition in the disk interior. This derives
interior compatibility from actual optimality rather
than postulating it. The remaining global weighted
closure/endpoint problem is not bypassed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def weakPhysicalUnweightedRadial (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  u 0 x/sqrt (radialWeight x.1)

def weakPhysicalUnweightedAngular (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  u 1 x/sqrt (angularWeight x.1)

theorem actual_physical_stream_current_inner_pair {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (S : CompactPhysicalCurrentData a b (compactStreamRadialCurrent ψ) (compactStreamAngularCurrent ψ))
    (u : DiskEnergyHilbert):
    inner ℝ u (compactPhysicalDualCurrent S)=
      ∫x,weakPhysicalUnweightedRadial u x*compactChartPartialA ψ x-
        weakPhysicalUnweightedAngular u x*compactChartPartialR ψ x ∂diskMeasure := by
  rw [actual_weak_energy_pair_integral]
  apply integral_congr_ae
  obtain ⟨R,A⟩:=actual_compact_physical_dual_current_reps S
  filter_upwards [R,A] with x U V
  rw [U,V]
  unfold weakPhysicalUnweightedRadial weakPhysicalUnweightedAngular compactStreamRadialCurrent compactStreamAngularCurrent
  ring

theorem actual_optimal_dual_inverse_weak_curl_free {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (U : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    let u:=actualWeakDualInverseGradient j D G
    (∫x,weakPhysicalUnweightedRadial u x*compactChartPartialA ψ x-
      weakPhysicalUnweightedAngular u x*compactChartPartialR ψ x ∂diskMeasure)=0 := by
  dsimp only
  let K:=actual_compact_stream_current_data C Q A L B R O S
  let w:=compactPhysicalDualCurrent K
  obtain ⟨M,W⟩:=actual_compact_stream_scaled_bounded C Q A L B R O S
  have T:=actual_compact_divergence_free_current_orthogonal H P K (actual_compact_stream_divergence_zero C)
  have Z:=actual_dual_optimal_inverse_orthogonal_bounded_variation H P F eps j J U D G w W T
  rw [actual_physical_stream_current_inner_pair K] at Z
  exact Z

#print axioms actual_optimal_dual_inverse_weak_curl_free
end AdS4CFT3.DiskQES.Angular
