import AdS4CFT3.ThermalHairPolarJointActualFiniteTransfer
import AdS4CFT3.ThermalHairPolarJointExteriorPhysicalMatrix
import AdS4CFT3.ThermalHairPolarSpectralBoundaryGerm

/-! # Joint finite-radius continuity of the original entire-ray construction

The physical exterior ray is defined by the already
existing compatible finite Cauchy solutions. Joint
continuity of its actual metric/matter fields on finite
nonsingular radii supplies the original polynomial
matrix continuity, and the true family theorem applies
literally to the chosen solutions. The BF Jordan readout
then varies jointly at every finite cutoff. No new global
ODE solution or assumed UV trajectory is introduced.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set Complex Flux Frequency
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

structure JointRayGeometryContinuity (H:X→RayGeometry a) (x0:X):Prop where
  lapse : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).lapse w.2) (x0,t)
  speed : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).speed w.2) (x0,t)
  redshift : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).redshift w.2) (x0,t)
  slope : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).slope w.2) (x0,t)
  potential : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).potential w.2) (x0,t)
  mass : ∀t:Ici a,ContinuousAt (fun w:X×Ici a=>(H w.1).mass w.2) (x0,t)

theorem JointRayGeometryContinuity.box {H:X→RayGeometry a} (C:JointRayGeometryContinuity H x0) (b:ℝ):
    JointExteriorChartContinuity (fun x=>(H x).box b) x0:=by
  let F:X×Icc a b→X×Ici a:=fun w=>(w.1,⟨w.2.val,w.2.property.1⟩)
  have S:Continuous F:=continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  have SC(t:Icc a b):Tendsto F (𝓝 (x0,t)) (𝓝 (x0,⟨t.val,t.property.1⟩)):=S.continuousAt.tendsto
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)).continuousAt
  · intro t
    exact (C.lapse ⟨t.val,t.property.1⟩).tendsto.comp (SC t)
  · intro t
    exact (C.speed ⟨t.val,t.property.1⟩).tendsto.comp (SC t)
  · intro t
    exact (C.redshift ⟨t.val,t.property.1⟩).tendsto.comp (SC t)
  · intro t
    exact (C.slope ⟨t.val,t.property.1⟩).tendsto.comp (SC t)
  · intro t
    exact (C.potential ⟨t.val,t.property.1⟩).tendsto.comp (SC t)
  · intro t
    exact (C.mass ⟨t.val,t.property.1⟩).tendsto.comp (SC t)

theorem actual_joint_ray_finite_continuity (H:X→RayGeometry a) (C:JointRayGeometryContinuity H x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0)
    (v:X→V) (V0:ContinuousAt v x0) {r:ℝ} (ar:a≤r):
    ContinuousAt (fun x=>(H x).solution (γ x) (lam x) (z x) (v x) r) x0:=by
  let M:=fun x=>actualMatrix ((H x).box r) (γ x) (lam x) (z x)
  let P:=fun x=>(H x).chosen ar (γ x) (lam x) (z x) (v x)
  have MC:ContinuousAt M x0:=joint_exterior_physical_matrix_continuity (fun x=>(H x).box r) (C.box r) γ lam z G A Z
  have PC:=true_joint_finite_family_continuity M v P MC V0 (Eventually.of_forall fun x=>(H x).chosen_row ar (γ x) (lam x) (z x) (v x))
  let t:Icc a r:=⟨r,ar,le_rfl⟩
  have Y:ContinuousAt (fun x=>P x t) x0:=(continuous_eval_const t).continuousAt.comp PC
  apply Y.congr_of_eventuallyEq
  exact Eventually.of_forall fun x=>(H x).box_value ar (γ x) (lam x) (z x) (v x) t

#print axioms actual_joint_ray_finite_continuity
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Filter Set Complex FiniteTransfer
open scoped Topology

theorem physicalState_joint_continuous {X:Type*} [TopologicalSpace X] {x0:X} {P:X→Cell}
    (C:ContinuousAt P x0) (r:ℝ):ContinuousAt (fun x=>physicalState r (P x)) x0:=by
  have row(i:Fin 5):ContinuousAt (fun x=>P x i) x0:=(continuous_apply i).continuousAt.comp C
  apply continuousAt_pi.mpr
  intro i;fin_cases i <;> dsimp [physicalState,canonScaled,jordan,pack] <;> fun_prop

theorem actual_joint_real_exterior_finite_wave {X:Type*} [TopologicalSpace X] {x0:X} {a g:ℝ}
    (d s Z φ p:X→ℝ→ℝ) (H:∀x,RealExterior a (d x) (s x) (Z x) (φ x) (p x) g)
    (C:JointRayGeometryContinuity (fun x=>(H x).chart) x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (A:ContinuousAt lam x0) (F:ContinuousAt z x0)
    (v:X→Cell) (V:ContinuousAt v x0) {r:ℝ} (hr:a≤r):
    ContinuousAt (fun x=>physicalState r ((H x).chart.solution (γ x) (lam x) (z x) (v x) r)) x0:=
  physicalState_joint_continuous (actual_joint_ray_finite_continuity (fun x=>(H x).chart) C γ lam z G A F v V hr) r

#print axioms actual_joint_real_exterior_finite_wave
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
