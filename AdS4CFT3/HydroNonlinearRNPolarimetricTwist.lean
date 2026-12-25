import AdS4CFT3.HydroNonlinearRNTotalRedistribution

/-!
# Rotation of spectral polarization makes the integrated bound strict

A failure of collinearity of the local traceless absorption matrix
with its *measured* finite-bias moment at one real frequency excludes
saturation of the sharp total-redistribution bound. Continuity means
this is not an almost-everywhere exception. The determinant test below
uses just three measured spectral entries at the chosen frequency.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

theorem alignment_components {x y : ℝ} (yp : 0<y) :
    let u:=alignedDetector x y; let R:=bandRadius x y
    R*(u.1^2-u.2^2)=x ∧ R*(2*u.1*u.2)=y := by
  let u:=alignedDetector x y; let c:=u.1^2-u.2^2; let s:=2*u.1*u.2; let R:=bandRadius x y
  have unit:unitDetector u := aligned_unit yp
  have U:c^2+s^2=1 := by calc c^2+s^2=(u.1^2+u.2^2)^2 := by unfold c s; ring
                               _=1 := by rw [unit]; norm_num
  have d:x*c+y*s=R := aligns_traceless yp
  have r:R^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have norm:(R*c-x)^2+(R*s-y)^2=0 := by
    linear_combination (norm:=ring) R^2*U-2*R*d-r
  change R*c=x ∧ R*s=y; constructor <;> nlinarith only [norm,sq_nonneg (R*c-x),sq_nonneg (R*s-y)]

theorem local_rotation_forces_loss {x y a b : ℝ} (yp : 0<y) (twist : x*b-y*a≠0) :
    let u:=alignedDetector x y
    a*(u.1^2-u.2^2)+b*(2*u.1*u.2)<bandRadius a b := by
  let u:=alignedDetector x y; let c:=u.1^2-u.2^2; let s:=2*u.1*u.2; let R:=bandRadius x y
  have U:unitDetector u := aligned_unit yp
  have h:a*c+b*s≤bandRadius a b := (le_abs_self _).trans (pure_span_bound _ _ U)
  apply lt_of_le_of_ne h; intro eq
  have circle:c^2+s^2=1 := by calc c^2+s^2=(u.1^2+u.2^2)^2 := by unfold c s; ring
                                   _=1 := by rw [U]; norm_num
  have lag:(a*c+b*s)^2+(b*c-a*s)^2=(a^2+b^2)*(c^2+s^2) := by ring
  rw [circle,mul_one,eq,show bandRadius a b^2=a^2+b^2 from Real.sq_sqrt (by positivity)] at lag
  have zero:b*c-a*s=0 := by nlinarith only [lag]
  obtain ⟨p,q⟩:=alignment_components (x:=x) yp
  change R*c=x at p; change R*s=y at q
  apply twist; rw [←p,←q]; linear_combination (norm:=ring) R*zero

theorem one_frequency_strict {β α b K ω : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let x:=3*pressureShift β α b; let y:=2*densityShift β α b
    let a:=difference β α b K metric metric ω-difference β α b K electricSource electricSource ω
    let v:=2*difference β α b K metric electricSource ω
    x*v-y*a≠0 → momentScale β K*bandRadius x y<∫t:ℝ,opticalSpread β α b K t := by
  dsimp only; intro twist
  apply lt_of_le_of_ne (total_redistribution bp ap lt kn); intro eq
  have e:=(equality_iff_fixed_alignment bp ap lt kn).mp eq.symm ω
  rw [spread_resolved] at e
  have h:=local_rotation_forces_loss (mul_pos (by norm_num : (0:ℝ)<2) (density_shift_positive bp lt)) twist
  exact (ne_of_lt h) e

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
