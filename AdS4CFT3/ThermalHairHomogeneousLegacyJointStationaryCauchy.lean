import AdS4CFT3.ThermalHairHomogeneousLegacyJointOpticalClock
import AdS4CFT3.ThermalHairPolarMovingStationaryCauchyContinuity

/-! # Original physically normalized stationary input at the moving matching radius

The actual original regular two-column SeedODE solution
has six joint advanced fields. Use the actual original
speed at the interior physical radius and the actual UV
zero-normalized optical clock; the historical stationary
conversion is therefore jointly continuous at the
moving matching point, with its true physical phase and
both prescribed normalizations retained.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Complex
open Polar.Flux Polar.Frequency Polar.FiniteTransfer
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

def originalMovingStationaryInput (R:ℝ→ℝ) (m χ:QBFArealChart→ℝ) (τ:ℝ→ℝ→ℝ)
    {a:ℝ} (s:X→ℝ) (z:X→ℂ) (seed:∀x,Seed (R (s x)) (R (s x)+a))
    {e:ℝ} (ep:0<e) (ea:e<a) (x:X):Cell:=
  stationary (R (s x)+e:ℝ) (movingOriginalSpeed R m χ (s x) e:ℂ) (z x)
    (Complex.exp (z x*(τ (s x) (R (s x)+e):ℂ)))
    (advancedAt (seed x) ⟨R (s x)+e,⟨by linarith,by linarith⟩⟩)

set_option maxHeartbeats 400000 in
theorem actual_original_moving_stationary_input_continuity
    {R δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (pos:∀s,∀r>R s,0<legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r)
    (cont:∀s,∀r>R s,ContinuousAt (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) r)
    (τ:ℝ→ℝ→ℝ)
    (τd:∀ᶠ s in 𝓝 b,∀r>R s,HasDerivAt (τ s) (1/legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r) r)
    (τUV:∀ᶠ s in 𝓝 b,Tendsto (τ s) atTop (𝓝 0))
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b) (z:X→ℂ) (Z:ContinuousAt z x0)
    (seed:∀x,Seed (R (s x)) (R (s x)+a))
    (C:ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (seed x)) x0)
    {e:ℝ} (ep:0<e) (ea:e<a):
    ContinuousAt (originalMovingStationaryInput R m χ τ s z seed ep ea) x0:=by
  have S0:ContinuousAt (fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2) (s x0,e):=by
    rw [sb];exact original_quartic_joint_speed_continuity gp Rc Rb D E e ep
  have L:ContinuousAt (fun x:X=>(s x,e)) x0:=sc.prodMk continuousAt_const
  have SS:ContinuousAt ((fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2) ∘ (fun x:X=>(s x,e))) x0:=ContinuousAt.comp (f:=fun x:X=>(s x,e)) (x:=x0) S0 L
  have T0:ContinuousAt (fun u:ℝ=>τ u (R u+e)) (s x0):=by
    rw [sb];exact actual_original_joint_boundary_normalized_clock gp hp Rc Rb D ep E pos cont τ τd τUV
  have TT:ContinuousAt (fun x:X=>τ (s x) (R (s x)+e)) x0:=T0.comp sc
  have R0:ContinuousAt R (s x0):=by rw [sb];exact Rc
  have RR:ContinuousAt (fun x:X=>R (s x)) x0:=R0.comp sc
  have sn:movingOriginalSpeed R m χ (s x0) e≠0:=(pos (s x0) _ (by linarith)).ne'
  exact actual_moving_stationary_cauchy_continuity (fun x=>R (s x)) (fun x=>movingOriginalSpeed R m χ (s x) e)
    (fun x=>τ (s x) (R (s x)+e)) z seed e ep ea RR SS sn TT Z C

#print axioms actual_original_moving_stationary_input_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
