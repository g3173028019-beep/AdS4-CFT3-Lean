import AdS4CFT3.ThermalHairHomogeneousLegacyActualHighAngularFamilyStability
import AdS4CFT3.ThermalHairPolarDynamicLocalPhysicalSourceCover

/-! # Exact remaining finite-band criterion for original coupled near-bald stability

The high-harmonic exclusion is already a theorem from
the actual original weighted quartic background. The
closed real growth problem for the remaining finite
compact sublevel therefore reduces precisely to:
(1) a growth-frequency bound uniform over that finite
sublevel, and (2) a nonzero actual locally normalized
physical source determinant at every bald-reference
point of its closed growth band, characterizing every
nearby growing mode. The reference endpoint includes
zero frequency. These assumptions are deliberately
visible rather than replacing the missing global
weighted comparison or actual static source matching
by a claim of unconditional all-mode stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_quartic_actual_coupled_stability_from_finite_band
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (lp:0<lam) (mp:0<μ) (ap:1<a)
    (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (onShell:∀s,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (physical:∀s l,0<l→LegacyQuarticPhysicalEnds (R s) γ l μ s h m χ φ)
    (lowCap:∀L>0,∃Q:ℝ,0≤Q∧∀ᶠ s in 𝓝 b,∀(i:ι) (z:ℂ),
      K.eigenvalue i≤L→0<z.re→RealRobinMode (legacyQuarticProblem (R s) γ (K.eigenvalue i) μ s h m χ φ) κ z→z.re≤Q)
    (localSource:∀i:ι,∀r≥(0:ℝ),∃d:ℝ×ℝ→ℂ,ContinuousAt d (b,r)∧d (b,r)≠0∧
      ∀ᶠ w in 𝓝 (b,r),0<w.2→RealRobinMode (legacyQuarticProblem (R w.1) γ (K.eigenvalue i) μ w.1 h m χ φ) κ (w.2:ℂ)→d w=0):
    ∀ᶠ s in 𝓝 b,∀(i:ι) (z:ℂ),0<z.re→
      ¬RealRobinMode (legacyQuarticProblem (R s) γ (K.eigenvalue i) μ s h m χ φ) κ z:=by
  obtain ⟨L,Lp,high⟩:=original_quartic_neighbor_high_harmonic_no_growth (lam:=lam) K gp hp lp mp ap cut Rc Rb D E onShell physical
  obtain ⟨Q,Qp,lo⟩:=lowCap L Lp
  let M:=fun i (w:ℝ×ℝ)=>RealRobinMode (legacyQuarticProblem (R w.1) γ (K.eigenvalue i) μ w.1 h m χ φ) κ (w.2:ℂ)
  have C:∀ᶠ s in 𝓝 b,∀i r,0<r→M i (s,r)→K.eigenvalue i≤L∧r≤Q:=by
    filter_upwards [high,lo] with s hs ls
    intro i r rp m0
    have z0:0<(r:ℂ).re:=by simpa using rp
    have iL:K.eigenvalue i≤L:=le_of_not_gt fun z=>hs i z r z0 m0
    exact ⟨iL,ls i r iL z0 m0⟩
  have loc:∀i,K.eigenvalue i≤L→∀r∈Icc (0:ℝ) Q,∃d:ℝ×ℝ→ℂ,ContinuousAt d (b,r)∧d (b,r)≠0∧
      ∀ᶠ w in 𝓝 (b,r),0<w.2→M i w→d w=0:=
    fun i _ r hr=>localSource i r hr.1
  have ex:=compact_local_physical_source_global_growth_exclusion K.eigenvalue M (K.finiteSublevel L) C loc
  filter_upwards [ex] with s es
  intro i z zp m0
  have BG:WeylBackground (legacyQuarticProblem (R s) γ (K.eigenvalue i) μ s h m χ φ):=
    (physical s (K.eigenvalue i) (K.positive i)).actual_original_legacy_WeylBackground (onShell s)
  have im:z.im=0:=BG.full_growth_real zp m0
  have zr:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [im]
  exact es i z.re zp (zr ▸ m0)

#print axioms original_quartic_actual_coupled_stability_from_finite_band
end AdS4CFT3.Scalar.Thermal.Homogeneous
