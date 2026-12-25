import AdS4CFT3.ThermalHairHomogeneousLegacyJointExteriorFrequencyChart
import AdS4CFT3.ThermalHairHomogeneousLegacyJointAbsoluteUVTail
import AdS4CFT3.ThermalHairPolarJointActualSourceMatrix

/-! # Genuine original near-bald family exterior source determinant continuity

The literal quartic family controls both ordinary finite
physical coefficients and the uniform UV residual on a
joint background/frequency neighborhood. Combine these
with the original real exterior ray (all six physical
rows) and actual incoming Cauchy columns at a common
absolute radius. The joint physical Robin and Dirichlet
determinants are continuous in (background,frequency),
including the static frequency. The only remaining
incoming-data condition is continuity of the original
physical normalized Cauchy columns at that radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

def originalExteriorJointState {R:ℝ→ℝ} {γ lam μ h a:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s) (v:ℝ × ℂ → Cell)
    (x:ℝ × ℂ) (r:ℝ):Cell:=
  physicalState r ((H x.1).chart.solution γ lam x.2 (v x) r)

set_option maxHeartbeats 600000 in
theorem actual_original_near_bald_exterior_source_determinants
    {R δ:ℝ→ℝ} {b γ lam μ h a:ℝ} {z0:ℂ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (a0:1<a) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s)
    (u v:ℝ × ℂ →Cell) (U:ContinuousAt u (b,z0)) (V:ContinuousAt v (b,z0))
    (κ:ℝ) (mp:0<μ):
    let Su:=JointActualBoundaryColumn.ofWave (originalExteriorJointState H u)
    let Sv:=JointActualBoundaryColumn.ofWave (originalExteriorJointState H v)
    ContinuousAt (Su.dirichletDeterminant Sv) (b,z0)∧ContinuousAt (Su.robinDeterminant Sv (fun _=>κ) (fun _=>μ)) (b,z0):=by
  have J:=actual_original_joint_exterior_chart gp a0 Rc Rb D E H
  have C:=joint_original_exterior_chart_with_frequency (z0:=z0) H J
  obtain ⟨M,Mp,Q⟩:=actual_original_joint_absolute_UV_tail (lam:=lam) (μ:=μ) (z0:=z0) gp hp Rc D E
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  exact actual_exterior_joint_source_determinants
    (fun x:ℝ × ℂ=>(A x.1).d) (fun x=>(A x.1).s) (fun x=>(A x.1).Z)
    (fun x=>qBFFamilySlice φ x.1) (fun x=>(A x.1).p) (fun x=>H x.1) C
    (fun _=>γ) (fun _=>lam) Prod.snd continuousAt_const continuousAt_const continuous_snd.continuousAt
    u v U V (fun _=>κ) (fun _=>μ) continuousAt_const continuousAt_const mp Mp Q

#print axioms actual_original_near_bald_exterior_source_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
