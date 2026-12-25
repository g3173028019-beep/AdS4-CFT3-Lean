import AdS4CFT3.ThermalHairHomogeneousLegacyJointActualSourceParameter
import AdS4CFT3.ThermalHairHomogeneousLegacyJointAbsoluteCauchyTransfer
import AdS4CFT3.ThermalHairPolarActualExteriorRestart

/-! # Actual BF source columns independent of the ordinary restart radius

The fixed-radius joint determinant theorem is for the
true exterior physical normalized state, not directly
for its moving matching radius. Exact equality of the
old real ray after restart proves literal equality of
each angular metric and BF logarithmic/finite source
coefficient on the neighboring physical backgrounds.
This bridge preserves the physical normalization and
does not need a second analytic source-column family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.Window Polar.FiniteTransfer Polar.Frequency Polar.UniformBoundary
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

def originalMovingSourceColumn {R:ℝ→ℝ} {γ lam μ h a:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (s:X→ℝ) (z:X→ℂ) (v:X→Cell):JointActualBoundaryColumn X:=
  JointActualBoundaryColumn.ofWave (fun x r=>physicalState r ((H (s x)).chart.solution γ lam (z x) (v x) r))

theorem physical_column_eq_of_eventual_ray_eq
    (y w:X→ℝ→Cell) (x:X) (E:y x=ᶠ[atTop] w x):
    (JointActualBoundaryColumn.ofWave y).metric x=(JointActualBoundaryColumn.ofWave w).metric x ∧
    (JointActualBoundaryColumn.ofWave y).slope x=(JointActualBoundaryColumn.ofWave w).slope x ∧
    (JointActualBoundaryColumn.ofWave y).finitePart x=(JointActualBoundaryColumn.ofWave w).finitePart x:=by
  have A:jointAngularTrace y x=ᶠ[atTop] jointAngularTrace w x:=by
    filter_upwards [E] with r h;exact congrArg (fun q:Cell=>q 2) h
  have B:jointBFSlopeTrace y x=ᶠ[atTop] jointBFSlopeTrace w x:=by
    filter_upwards [E] with r h;unfold jointBFSlopeTrace;rw [h]
  have C0:jointBFValueTrace y x=ᶠ[atTop] jointBFValueTrace w x:=by
    filter_upwards [E,B] with r e b;unfold jointBFValueTrace;rw [e,b]
  refine ⟨?_,?_,?_⟩
  · change limUnder atTop (jointAngularTrace y x)=limUnder atTop (jointAngularTrace w x)
    unfold Filter.limUnder;rw [Filter.map_congr A]
  · change limUnder atTop (jointBFSlopeTrace y x)=limUnder atTop (jointBFSlopeTrace w x)
    unfold Filter.limUnder;rw [Filter.map_congr B]
  · change limUnder atTop (jointBFValueTrace y x)=limUnder atTop (jointBFValueTrace w x)
    unfold Filter.limUnder;rw [Filter.map_congr C0]

theorem original_physical_source_restart_rows
    {R:ℝ→ℝ} {γ lam μ h a c:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (K:∀u,OriginalQuarticRealExterior R γ lam μ h c m χ φ u)
    (s:X→ℝ) (z:X→ℂ) (v:X→Cell) (x:X) (ac:R (s x)+a≤c):
    let U:=originalSourceColumn K s z (originalAbsoluteCauchy H s z v c)
    let V:=originalMovingSourceColumn H s z v
    U.metric x=V.metric x∧U.slope x=V.slope x∧U.finitePart x=V.finitePart x:=by
  let y:=fun x r=>physicalState r ((K (s x)).chart.solution γ lam (z x) (originalAbsoluteCauchy H s z v c x) r)
  let w:=fun x r=>physicalState r ((H (s x)).chart.solution γ lam (z x) (v x) r)
  have E:y x=ᶠ[atTop] w x:=by
    filter_upwards [eventually_ge_atTop c] with r hr
    exact actual_real_physical_boundary_restart (H (s x)) (K (s x)) ac γ lam (z x) (v x) hr
  exact physical_column_eq_of_eventual_ray_eq y w x E

theorem original_physical_source_restart_determinants
    {R:ℝ→ℝ} {γ lam μ h a c:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (K:∀u,OriginalQuarticRealExterior R γ lam μ h c m χ φ u)
    (s:X→ℝ) (z:X→ℂ) (u v:X→Cell) (ac:∀ᶠ x in 𝓝 x0,R (s x)+a≤c) (κ:ℝ):
    let U:=originalSourceColumn K s z (originalAbsoluteCauchy H s z u c)
    let V:=originalSourceColumn K s z (originalAbsoluteCauchy H s z v c)
    let E:=originalMovingSourceColumn H s z u
    let F:=originalMovingSourceColumn H s z v
    U.dirichletDeterminant V=ᶠ[𝓝 x0] E.dirichletDeterminant F ∧
    U.robinDeterminant V (fun _=>κ) (fun _=>μ)=ᶠ[𝓝 x0] E.robinDeterminant F (fun _=>κ) (fun _=>μ):=by
  dsimp only
  constructor
  · filter_upwards [ac] with x hx
    have U:=original_physical_source_restart_rows H K s z u x hx
    have V:=original_physical_source_restart_rows H K s z v x hx
    dsimp [JointActualBoundaryColumn.dirichletDeterminant]
    rw [U.1,U.2.1,V.1,V.2.1]
  · filter_upwards [ac] with x hx
    have U:=original_physical_source_restart_rows H K s z u x hx
    have V:=original_physical_source_restart_rows H K s z v x hx
    dsimp [JointActualBoundaryColumn.robinDeterminant,JointActualBoundaryColumn.physicalRobin,JointActualBoundaryColumn.scaledPart]
    rw [U.1,U.2.1,U.2.2,V.1,V.2.1,V.2.2]

#print axioms original_physical_source_restart_rows
#print axioms original_physical_source_restart_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
