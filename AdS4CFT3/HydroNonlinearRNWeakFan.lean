import AdS4CFT3.HydroNonlinearRNBoostedFront
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak flux and entropy identities for the two moving fronts and contact

Physical densities and fluxes are constant on the four cells separated
by −v t, 0 and +v t. Pair them with an arbitrary spatial test function
in a finite interval containing the fronts. This elementary weak
formulation is sensitive to the delta contributions at *both* shocks;
it is stronger than checking the smooth regions alone.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real MeasureTheory Set Filter
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

structure Four where
  left : ℝ
  midLeft : ℝ
  midRight : ℝ
  right : ℝ

def pairing (C : Four) (v A t : ℝ) (f : ℝ → ℝ) :=
  C.left*(∫ x in -A..(-v*t),f x)+C.midLeft*(∫ x in (-v*t)..0,f x)+
  C.midRight*(∫ x in 0..v*t,f x)+C.right*(∫ x in v*t..A,f x)

def currentsMatch (v : ℝ) (U F : Four) : Prop :=
  fluxRelative (-v) U.left F.left=fluxRelative (-v) U.midLeft F.midLeft ∧
  F.midLeft=F.midRight ∧
  fluxRelative v U.midRight F.midRight=fluxRelative v U.right F.right

def productionL (v : ℝ) (U F : Four) :=
  fluxRelative (-v) U.midLeft F.midLeft-fluxRelative (-v) U.left F.left
def productionR (v : ℝ) (U F : Four) :=
  fluxRelative v U.right F.right-fluxRelative v U.midRight F.midRight

theorem pairing_ftc (C : Four) (v A t : ℝ) {f g : ℝ → ℝ} (G : ∀x,HasDerivAt f (g x) x)
    (gc : Continuous g) :
    pairing C v A t g=C.left*(f (-v*t)-f (-A))+C.midLeft*(f 0-f (-v*t))+
    C.midRight*(f (v*t)-f 0)+C.right*(f A-f (v*t)) := by
  have e:∀a b:ℝ,(∫x in a..b,g x)=f b-f a := fun a b=>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>G x) (gc.intervalIntegrable a b)
  unfold pairing; rw [e,e,e,e]

theorem mass_pairing_deriv (U : Four) (v A t : ℝ) {f : ℝ → ℝ} (fc : Continuous f) :
    HasDerivAt (fun τ=>pairing U v A τ f)
      ((-v)*(U.left-U.midLeft)*f (-v*t)+v*(U.midRight-U.right)*f (v*t)) t := by
  let p:=fun x:ℝ=>∫ξ in (0:ℝ)..x,f ξ
  have D:∀x,HasDerivAt p (f x) x := fun x=>intervalIntegral.integral_hasDerivAt_right
    (fc.intervalIntegrable _ _) fc.aestronglyMeasurable.stronglyMeasurableAtFilter fc.continuousAt
  have T:=hasDerivAt_id' t
  have L:HasDerivAt (fun τ:ℝ=>p (-v*τ)) (f (-v*t)*(-v)) t := by
    simpa only [mul_one,Function.comp_def] using (D (-v*t)).comp t (T.const_mul (-v))
  have R:HasDerivAt (fun τ:ℝ=>p (v*τ)) (f (v*t)*v) t := by
    simpa only [mul_one,Function.comp_def] using (D (v*t)).comp t (T.const_mul v)
  have a:=(L.sub_const (p (-A))).const_mul U.left
  have b:=(L.const_sub (p 0)).const_mul U.midLeft
  have c:=(R.sub_const (p 0)).const_mul U.midRight
  have d:=(R.const_sub (p A)).const_mul U.right
  apply (((a.fun_add b).fun_add c).fun_add d).congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun x=>pairing_ftc U v A x D fc)) |>.congr_deriv
  ring

/-- Exact distributional production, including a possible stationary
contact contribution. No sign is presupposed on the shock coefficients. -/
theorem distributional_identity (U F : Four) (v A t : ℝ) {f g : ℝ → ℝ} (G : ∀x,HasDerivAt f (g x) x)
    (gc : Continuous g) (L : f (-A)=0) (R : f A=0) :
    deriv (fun τ=>pairing U v A τ f) t-pairing F v A t g=
    productionL v U F*f (-v*t)+(F.midRight-F.midLeft)*f 0+productionR v U F*f (v*t) := by
  have fc:=continuous_iff_continuousAt.mpr (fun x=>(G x).continuousAt)
  rw [(mass_pairing_deriv U v A t fc).deriv,pairing_ftc F v A t G gc,L,R]
  unfold productionL productionR fluxRelative; ring

theorem weak_conservation {U F : Four} {v : ℝ} (H : currentsMatch v U F) (A t : ℝ) {f g : ℝ → ℝ}
    (G : ∀x,HasDerivAt f (g x) x) (gc : Continuous g) (L : f (-A)=0) (R : f A=0) :
    deriv (fun τ=>pairing U v A τ f) t=pairing F v A t g := by
  have d:=distributional_identity U F v A t G gc L R
  unfold productionL productionR at d
  rw [H.1,H.2.1,H.2.2] at d; simpa using sub_eq_zero.mp (by simpa using d)

theorem positive_shock_measure {U F : Four} {v : ℝ} (left : 0<productionL v U F) (right : 0<productionR v U F)
    (center : F.midLeft=F.midRight) (A t : ℝ) {f g : ℝ → ℝ}
    (G : ∀x,HasDerivAt f (g x) x) (gc : Continuous g) (L : f (-A)=0) (R : f A=0)
    (fpos : ∀x,0≤f x) (seen : 0<f (-v*t) ∨ 0<f (v*t)) :
    pairing F v A t g<deriv (fun τ=>pairing U v A τ f) t := by
  apply sub_pos.mp; rw [distributional_identity U F v A t G gc L R,center,sub_self,zero_mul,add_zero]
  rcases seen with a|b
  · exact add_pos_of_pos_of_nonneg (mul_pos left a) (mul_nonneg right.le (fpos _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg left.le (fpos _)) (mul_pos right b)

theorem right_trace (C : Four) (v A : ℝ) {f : ℝ → ℝ} (fc : Continuous f) :
    Tendsto (fun t=>pairing C v A t f) (𝓝[>] 0)
      (𝓝 (C.left*(∫x in -A..0,f x)+C.right*(∫x in 0..A,f x))) := by
  have h:=(mass_pairing_deriv C v A 0 fc).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa [pairing] using h

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
