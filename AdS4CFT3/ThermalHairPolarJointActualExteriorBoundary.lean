import AdS4CFT3.ThermalHairPolarJointActualRayContinuity
import AdS4CFT3.ThermalHairPolarJointUVWindowConstruction

/-! # Actual full exterior-to-UV joint physical source theorem

For the original real exterior construction with its
true quartic Einstein–KG normalization and joint actual
finite physical coefficient paths, the incoming Cauchy
data determine the literal old ray. A joint normalized
UV coefficient envelope M/r produces one common physical
UV cutoff. We obtain the joint terminal metric and both
BF boundary source coefficients of that ray; the physical
Robin source is their real mixed combination. This is
not a proof that its source determinant never vanishes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Filter Set Complex FiniteTransfer UniformBoundary
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a g:ℝ}

def realExteriorJointState (d s Z φ p:X→ℝ→ℝ) (H:∀x,RealExterior a (d x) (s x) (Z x) (φ x) (p x) g)
    (γ lam z:X→ℂ) (v:X→Cell) (x:X) (r:ℝ):Cell:=
  physicalState r ((H x).chart.solution (γ x) (lam x) (z x) (v x) r)

theorem actual_real_exterior_joint_source_continuity
    (d s Z φ p:X→ℝ→ℝ) (H:∀x,RealExterior a (d x) (s x) (Z x) (φ x) (p x) g)
    (C:JointRayGeometryContinuity (fun x=>(H x).chart) x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (A:ContinuousAt lam x0) (F:ContinuousAt z x0)
    (v:X→Cell) (V0:ContinuousAt v x0) (κ:X→ℂ) (K:ContinuousAt κ x0)
    {M:ℝ} (Mp:0≤M)
    (tail:∀ᶠ w:X×ℝ in 𝓝 x0 ×ˢ atTop,∀u:Cell,
      ‖residual (actualGeo (d w.1) (s w.1) (Z w.1) (φ w.1) (p w.1) g w.2)
        (γ w.1) (lam w.1) (z w.1) u‖≤(M/w.2)*‖u‖):
    let y:=realExteriorJointState d s Z φ p H γ lam z v
    ContinuousAt (jointTerminal (jointAngularTrace y)) x0∧
    ContinuousAt (jointTerminal (jointBFSlopeTrace y)) x0∧
    ContinuousAt (jointTerminal (jointBFValueTrace y)) x0∧
    ContinuousAt (fun x=>κ x*jointTerminal (jointBFSlopeTrace y) x-jointTerminal (jointBFValueTrace y) x) x0:=by
  dsimp only
  let y:=realExteriorJointState d s Z φ p H γ lam z v
  let q:=fun x=>actualGeo (d x) (s x) (Z x) (φ x) (p x) g
  have rad:∀ᶠ x in 𝓝 x0,∀r>a,HasDerivAt (y x)
      ((r:ℂ)⁻¹ • (damp (y x r)+jointUVResidual q γ lam z y x r)) r:=by
    apply Eventually.of_forall
    intro x r hr
    have J:=exterior_uv_equation (H x).chart (γ x) (lam x) (z x) (v x) hr
    dsimp only at J
    rw [(H x).uv_identity] at J
    exact J
  have finite:∀r>a,ContinuousAt (fun x=>y x r) x0:=fun r hr=>
    actual_joint_real_exterior_finite_wave d s Z φ p H C γ lam z G A F v V0 hr.le
  exact joint_UV_sources_from_common_coefficient_tail Mp q γ lam z y tail rad finite κ K

#print axioms actual_real_exterior_joint_source_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
