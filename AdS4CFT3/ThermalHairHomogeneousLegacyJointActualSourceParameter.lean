import AdS4CFT3.ThermalHairHomogeneousLegacyJointSourceParameter
import AdS4CFT3.ThermalHairPolarJointActualSourceMatrix

/-! # Original actual BF source determinant on an arbitrary physical parameter domain

The parameter-dependent original exterior coefficients
and one genuine common BF tail are now consequences of
the original weighted quartic on-shell family. Thus the
full physical angular metric/Dirichlet and renormalized
Robin two-column determinants are continuous on the
actual background-frequency domain from true Cauchy
continuity at one fixed absolute ordinary radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

def originalSourceColumn {R:ℝ→ℝ} {γ lam μ h a:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s)
    (s:X→ℝ) (z:X→ℂ) (v:X→Cell):JointActualBoundaryColumn X:=
  JointActualBoundaryColumn.ofWave (fun x r=>physicalState r ((H (s x)).chart.solution γ lam (z x) (v x) r))

set_option maxHeartbeats 400000 in
theorem actual_original_joint_source_parameter_determinants
    {R δ:ℝ→ℝ} {b γ lam μ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (a0:1<a) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (H:∀u,OriginalQuarticRealExterior R γ lam μ h a m χ φ u)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b) (z:X→ℂ) (Z:ContinuousAt z x0)
    (u v:X→Cell) (U:ContinuousAt u x0) (V:ContinuousAt v x0)
    (κ:ℝ) (mp:0<μ):
    let Su:=originalSourceColumn H s z u
    let Sv:=originalSourceColumn H s z v
    ContinuousAt (Su.dirichletDeterminant Sv) x0∧ContinuousAt (Su.robinDeterminant Sv (fun _=>κ) (fun _=>μ)) x0:=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let d:=fun x:X=>(A (s x)).d
  let S:=fun x:X=>(A (s x)).s
  let B:=fun x:X=>(A (s x)).Z
  let p:=fun x:X=>(A (s x)).p
  let f:=fun x:X=>qBFFamilySlice φ (s x)
  let K:∀x,RealExterior a (d x) (S x) (B x) (f x) (p x) h:=fun x=>H (s x)
  have J:=actual_original_joint_exterior_chart gp a0 Rc Rb D E H
  have C:JointRayGeometryContinuity (fun x=>(K x).chart) x0:=original_joint_exterior_chart_parameter_comp H J s sc sb
  obtain ⟨M,Mp,Q⟩:=original_joint_absolute_UV_tail_parameter_comp (lam:=lam) (μ:=μ) gp hp Rc D E s sc sb z Z
  have F:∀ᶠ w:X×ℝ in 𝓝 x0 ×ˢ atTop,∀q:Cell,
      ‖residual (actualGeo (d w.1) (S w.1) (B w.1) (f w.1) (p w.1) h w.2)
        γ lam (z w.1) q‖≤(M/w.2)*‖q‖:=Q
  exact actual_exterior_joint_source_determinants d S B f p K C
    (fun _=>γ) (fun _=>lam) z continuousAt_const continuousAt_const Z
    u v U V (fun _=>κ) (fun _=>μ) continuousAt_const continuousAt_const mp Mp F

#print axioms actual_original_joint_source_parameter_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
