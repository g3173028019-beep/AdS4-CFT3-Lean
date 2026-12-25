import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCoefficients
import AdS4CFT3.HydroElectricRNFiniteKRegularTip
/-!
# Exact identification of the near-horizon Taylor equation with genuine RN EF fields
The x=1-u reflection reverses the first derivative and
leaves the second derivative unchanged. Thus the polynomial
regular-singular equation used for the analytic continuation
is precisely the original actual EF equation. Both directions
are shown on each open near-horizon interval.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def reverseField (Y:ℝ→ℂ) (x:ℝ):ℂ:=Y (1-x)
def reverseSlope (D:ℝ→ℂ) (x:ℝ):ℂ:= -D (1-x)

lemma reflection_deriv (x:ℝ):HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
  simpa using (hasDerivAt_id' x).const_sub 1

lemma reverse_first {Y:ℝ→ℂ} {D:ℂ} {x:ℝ} (H:HasDerivAt Y D (1-x)):
    HasDerivAt (reverseField Y) (-D) x:=by
  have T:=H.scomp x (reflection_deriv x)
  change HasDerivAt (fun t:ℝ=>Y (1-t)) (-D) x
  simpa [Function.comp_def] using T

lemma reverse_second {Y:ℝ→ℂ} {D:ℂ} {x:ℝ} (H:HasDerivAt Y D (1-x)):
    HasDerivAt (reverseSlope Y) D x:=by
  have T:=reverse_first H
  change HasDerivAt (fun t:ℝ=>Y (1-t)) (-D) x at T
  change HasDerivAt (fun t:ℝ=> -Y (1-t)) D x
  simpa only [neg_neg] using T.fun_neg

structure HorizonRegularOn (a K c:ℝ) (s:ℂ) (r:ℝ) (Y D:ℝ→ℂ):Prop where
  fieldC:ContinuousOn Y (Icc 0 r)
  slopeC:ContinuousOn D (Icc 0 r)
  equation:∀x∈Ioo (0:ℝ) r,∃Z:ℂ,HasDerivAt Y (D x) x∧HasDerivAt D Z x∧
    (horizonPoly a x:ℂ)*Z+((horizonPolySlope a x:ℂ)+2*s)*D x-
      (horizonPotential a K c x:ℂ)*Y x=0

theorem actual_EF_reflect_horizon {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} {r:ℝ}
    (A:RegularEF a K c s Y D) (R0:0<r) (R1:r≤1):
    HorizonRegularOn a K c s r (reverseField Y) (reverseSlope D):=by
  have M:MapsTo (fun x:ℝ=>1-x) (Icc 0 r) (Icc 0 1):=by
    intro x X
    exact ⟨by linarith [X.2],by linarith [X.1]⟩
  have C:Continuous (fun x:ℝ=>1-x):=continuous_const.sub continuous_id
  refine ⟨A.fieldC.comp C.continuousOn M,(A.slopeC.comp C.continuousOn M).neg,?_⟩
  intro x X
  have U:1-x∈Ioo (0:ℝ) 1:=⟨by linarith [X.2],by linarith [X.1]⟩
  obtain ⟨Z,P,Q,E⟩:=A.equation (1-x) U
  refine ⟨Z,reverse_first P,reverse_second Q,?_⟩
  unfold reverseField reverseSlope
  rw [←hot_horizon_poly_exact,←hot_horizon_slope_exact,←hot_horizon_potential_exact]
  push_cast
  linear_combination (norm:=ring) E

theorem reflected_horizon_original_equation {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} {r:ℝ}
    (A:HorizonRegularOn a K c s r Y D) {u:ℝ} (U:u∈Ioo (1-r) 1):
    ∃Z:ℂ,HasDerivAt (reverseField Y) (reverseSlope D u) u∧
      HasDerivAt (reverseSlope D) Z u∧
      (f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*reverseSlope D u-(V a K c u:ℂ)*reverseField Y u=0:=by
  have X:1-u∈Ioo (0:ℝ) r:=⟨by linarith [U.2],by linarith [U.1]⟩
  obtain ⟨Z,P,Q,E⟩:=A.equation (1-u) X
  refine ⟨Z,reverse_first P,reverse_second Q,?_⟩
  have h:1-(1-u)=u:=by ring
  rw [←hot_horizon_poly_exact,←hot_horizon_slope_exact,←hot_horizon_potential_exact,h] at E
  unfold reverseField reverseSlope
  push_cast at E
  linear_combination (norm:=ring) E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
