import AdS4CFT3.ThermalHairPolarMovingNormalizedSeedContinuity
import AdS4CFT3.ThermalHairPolarFinitePhysicalFlow

/-! # True physical stationary Cauchy data at a fixed moving distance

The six actual regular advanced fields now vary jointly
in their translated path norm. At a fixed positive
moving distance their ordinary evaluation, actual speed
and radius, and boundary-normalized optical factor
produce exactly the historical stationary five-cell state.
No division by frequency enters this conversion, so the
same matching Cauchy column also includes z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex Polar.Flux Polar.FiniteTransfer
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

theorem actual_moving_stationary_cauchy_continuity
    (R s τ:X→ℝ) (z:X→ℂ) (seed:∀x,Seed (R x) (R x+a)) (e:ℝ) (ep:0<e) (ea:e<a)
    (r:ContinuousAt R x0) (S:ContinuousAt s x0) (sn:s x0≠0)
    (T:ContinuousAt τ x0) (Z:ContinuousAt z x0)
    (C:ContinuousAt (fun x=>movingSeedComponents (R x) a (seed x)) x0):
    ContinuousAt (fun x=>stationary (R x+e:ℝ) (s x:ℂ) (z x)
      (Complex.exp (z x*(τ x:ℂ))) (advancedAt (seed x) ⟨R x+e,⟨by linarith,by linarith⟩⟩)) x0:=by
  let t:Icc (0:ℝ) a:=⟨e,⟨ep.le,ea.le⟩⟩
  let v:=fun x=>advancedAt (seed x) ⟨R x+e,⟨by linarith,by linarith⟩⟩
  have C0(i:Fin 6):ContinuousAt (fun x=>movingSeedComponents (R x) a (seed x) i t) x0:=
    (continuous_eval_const t).continuousAt.comp ((continuous_apply i).continuousAt.comp C)
  have A0:ContinuousAt (fun x=>(v x).size) x0:=C0 0
  have A1:ContinuousAt (fun x=>(v x).matter) x0:=C0 1
  have A2:ContinuousAt (fun x=>(v x).shift) x0:=C0 5
  have A3:ContinuousAt (fun x=>(v x).normal) x0:=C0 4
  have A4:ContinuousAt (fun x=>(v x).lapse) x0:=C0 2
  have r0:ContinuousAt (fun x=>((R x+e:ℝ):ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp (r.add continuousAt_const)
  have s0:ContinuousAt (fun x=>(s x:ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp S
  have t0:ContinuousAt (fun x=>(τ x:ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp T
  have h:ContinuousAt (fun x=>Complex.exp (z x*(τ x:ℂ))) x0:=Complex.continuous_exp.continuousAt.comp (Z.mul t0)
  have ns:((s x0:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr sn
  change ContinuousAt (fun x=>stationary (R x+e:ℝ) (s x:ℂ) (z x) (Complex.exp (z x*(τ x:ℂ))) (v x)) x0
  apply continuousAt_pi.mpr
  intro i;fin_cases i
  · exact (h.mul A4).div s0 ns
  · exact h.mul ((A4.div s0 ns).add (s0.mul A2))
  · exact h.mul A0
  · exact h.mul A1
  · exact (h.mul (r0.pow 2)).mul ((s0.mul A3).add (Z.mul A1))

#print axioms actual_moving_stationary_cauchy_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
