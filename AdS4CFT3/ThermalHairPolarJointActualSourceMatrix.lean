import AdS4CFT3.ThermalHairPolarJointActualExteriorBoundary
import AdS4CFT3.ThermalHairPolarDynamicJointCompactSourcePersistence

/-! # Joint actual two-source determinant, including the true renormalization scale

The two literal normalized Cauchy columns propagate by
the original real exterior. Their terminal physical BF
finite part at μ is β+log(μ)α; the mixed source is
(κ−log μ)α−β. Thus both the Dirichlet and physical Robin
source determinants are jointly continuous from the true
exterior theorem. This supports the compact finite-band
persistence argument when the true incoming Cauchy
normalizations and the reference nonzero determinant
are supplied, including z=0 rather than a limiting
nonzero-frequency formula.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Filter Set Complex FiniteTransfer UniformBoundary
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a g:ℝ}

structure JointActualBoundaryColumn (X:Type*) where
  metric : X→ℂ
  slope : X→ℂ
  finitePart : X→ℂ

namespace JointActualBoundaryColumn

def ofWave (y:X→ℝ→Cell):JointActualBoundaryColumn X where
  metric:=jointTerminal (jointAngularTrace y)
  slope:=jointTerminal (jointBFSlopeTrace y)
  finitePart:=jointTerminal (jointBFValueTrace y)

def scaledPart (U:JointActualBoundaryColumn X) (μ:X→ℝ) (x:X):ℂ:=
  U.finitePart x+(Real.log (μ x):ℂ)*U.slope x

def physicalRobin (U:JointActualBoundaryColumn X) (κ μ:X→ℝ) (x:X):ℂ:=
  (κ x:ℂ)*U.slope x-U.scaledPart μ x

def dirichletDeterminant (U V:JointActualBoundaryColumn X) (x:X):ℂ:=
  U.metric x*V.slope x-V.metric x*U.slope x

def robinDeterminant (U V:JointActualBoundaryColumn X) (κ μ:X→ℝ) (x:X):ℂ:=
  U.metric x*V.physicalRobin κ μ x-V.metric x*U.physicalRobin κ μ x

structure IsContinuousAt (U:JointActualBoundaryColumn X) (x:X):Prop where
  metric : ContinuousAt U.metric x
  slope : ContinuousAt U.slope x
  finitePart : ContinuousAt U.finitePart x

theorem physicalRobin_continuousAt (U:JointActualBoundaryColumn X) (C:U.IsContinuousAt x0)
    (κ μ:X→ℝ) (K:ContinuousAt κ x0) (M:ContinuousAt μ x0) (mp:0<μ x0):
    ContinuousAt (U.physicalRobin κ μ) x0:=by
  have J:ContinuousAt (fun x=>(Real.log (μ x):ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log mp.ne').comp M)
  have H:ContinuousAt (fun x=>(κ x:ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp K
  exact (H.mul C.slope).sub (C.finitePart.add (J.mul C.slope))

theorem dirichletDeterminant_continuousAt (U V:JointActualBoundaryColumn X)
    (C:U.IsContinuousAt x0) (D:V.IsContinuousAt x0):
    ContinuousAt (U.dirichletDeterminant V) x0:=(C.metric.mul D.slope).sub (D.metric.mul C.slope)

theorem robinDeterminant_continuousAt (U V:JointActualBoundaryColumn X)
    (C:U.IsContinuousAt x0) (D:V.IsContinuousAt x0)
    (κ μ:X→ℝ) (K:ContinuousAt κ x0) (M:ContinuousAt μ x0) (mp:0<μ x0):
    ContinuousAt (U.robinDeterminant V κ μ) x0:=
  (C.metric.mul (physicalRobin_continuousAt V D κ μ K M mp)).sub
    (D.metric.mul (physicalRobin_continuousAt U C κ μ K M mp))
end JointActualBoundaryColumn

theorem actual_exterior_joint_source_determinants
    (d s Z φ p:X→ℝ→ℝ) (H:∀x,RealExterior a (d x) (s x) (Z x) (φ x) (p x) g)
    (C:JointRayGeometryContinuity (fun x=>(H x).chart) x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (A:ContinuousAt lam x0) (F:ContinuousAt z x0)
    (u v:X→Cell) (U:ContinuousAt u x0) (V:ContinuousAt v x0)
    (κ μ:X→ℝ) (K:ContinuousAt κ x0) (M:ContinuousAt μ x0) (mp:0<μ x0)
    {L:ℝ} (Lp:0≤L)
    (tail:∀ᶠ w:X×ℝ in 𝓝 x0 ×ˢ atTop,∀q:Cell,
      ‖residual (actualGeo (d w.1) (s w.1) (Z w.1) (φ w.1) (p w.1) g w.2)
        (γ w.1) (lam w.1) (z w.1) q‖≤(L/w.2)*‖q‖):
    let Su:=JointActualBoundaryColumn.ofWave (realExteriorJointState d s Z φ p H γ lam z u)
    let Sv:=JointActualBoundaryColumn.ofWave (realExteriorJointState d s Z φ p H γ lam z v)
    ContinuousAt (Su.dirichletDeterminant Sv) x0∧ContinuousAt (Su.robinDeterminant Sv κ μ) x0:=by
  dsimp only
  let Su:=JointActualBoundaryColumn.ofWave (realExteriorJointState d s Z φ p H γ lam z u)
  let Sv:=JointActualBoundaryColumn.ofWave (realExteriorJointState d s Z φ p H γ lam z v)
  have C1:=actual_real_exterior_joint_source_continuity d s Z φ p H C γ lam z G A F u U (fun _=>0) continuousAt_const Lp tail
  have C2:=actual_real_exterior_joint_source_continuity d s Z φ p H C γ lam z G A F v V (fun _=>0) continuousAt_const Lp tail
  have J1:Su.IsContinuousAt x0:=⟨C1.1,C1.2.1,C1.2.2.1⟩
  have J2:Sv.IsContinuousAt x0:=⟨C2.1,C2.2.1,C2.2.2.1⟩
  exact ⟨Su.dirichletDeterminant_continuousAt Sv J1 J2,Su.robinDeterminant_continuousAt Sv J1 J2 κ μ K M mp⟩

#print axioms actual_exterior_joint_source_determinants
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
