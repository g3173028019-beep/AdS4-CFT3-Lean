import AdS4CFT3.HydroNonlinearRNOpticalInertia

/-!
# Optimal orthonormal probes of isothermal absorption redistribution

Normalize columns in the already calibrated physical stress/current
source coordinates. The two eigenchannels of the finite-bias area
matrix are both directly realizable by real, orthogonal unit detectors.
Their signed areas and the maximal contrast are obtained in closed
form at every nonzero wave number, without fitting any individual
frequency trace.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def rotateDetector (u : Source) : Source := (-u.2,u.1)
def unitDetector (u : Source) := u.1^2+u.2^2=1
def bandRadius (x y : ℝ) := Real.sqrt (x^2+y^2)
def alignmentNorm (x y : ℝ) := Real.sqrt ((bandRadius x y+x)^2+y^2)
def alignedDetector (x y : ℝ) : Source := ((bandRadius x y+x)/alignmentNorm x y,y/alignmentNorm x y)

theorem rotation_unit {u : Source} (U : unitDetector u) : unitDetector (rotateDetector u) ∧
    u.1*(rotateDetector u).1+u.2*(rotateDetector u).2=0 := by
  unfold unitDetector rotateDetector at *; dsimp; exact ⟨by rw [neg_sq,add_comm,U],by ring⟩

theorem alignment_identity {x y : ℝ} (yp : 0<y) :
    0<bandRadius x y ∧ 0<alignmentNorm x y ∧
    alignmentNorm x y^2=2*bandRadius x y*(bandRadius x y+x) := by
  have e:bandRadius x y^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have d:0<bandRadius x y := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos yp))
  have s:0<alignmentNorm x y := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos yp))
  refine ⟨d,s,?_⟩; unfold alignmentNorm; rw [Real.sq_sqrt (by positivity)]
  linear_combination (norm:=ring) -e

theorem aligned_unit {x y : ℝ} (yp : 0<y) : unitDetector (alignedDetector x y) := by
  unfold unitDetector alignedDetector; dsimp
  rw [div_pow,div_pow,←add_div]; change _/alignmentNorm x y^2=1
  have p:0<alignmentNorm x y := (alignment_identity yp).2.1
  apply (div_eq_one_iff_eq (sq_pos_of_pos p).ne').mpr
  exact (Real.sq_sqrt (by positivity)).symm

theorem aligns_traceless {x y : ℝ} (yp : 0<y) :
    let u:=alignedDetector x y
    x*(u.1^2-u.2^2)+y*(2*u.1*u.2)=bandRadius x y := by
  have r:=alignment_identity (x:=x) yp
  have e:bandRadius x y^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  dsimp [alignedDetector]; field_simp [r.2.1.ne']
  rw [r.2.2]
  linear_combination (norm:=ring) (-2*bandRadius x y-x)*e

theorem pure_span_bound (x y : ℝ) {u : Source} (U : unitDetector u) :
    |x*(u.1^2-u.2^2)+y*(2*u.1*u.2)|≤bandRadius x y := by
  let c:=u.1^2-u.2^2; let s:=2*u.1*u.2
  have circle:c^2+s^2=1 := by
    calc c^2+s^2=(u.1^2+u.2^2)^2 := by unfold c s; ring
         _=1 := by rw [U]; norm_num
  have rad:bandRadius x y^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have lag:(x*c+y*s)^2+(x*s-y*c)^2=(x^2+y^2)*(c^2+s^2) := by ring
  rw [circle,mul_one] at lag
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]; change (x*c+y*s)^2≤_
  linarith only [lag,sq_nonneg (x*s-y*c)]

def sourceSpread (β α b K : ℝ) (u : Source) :=
  measuredArea β α b K u u-measuredArea β α b K (rotateDetector u) (rotateDetector u)

theorem integrated_probe_span {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) (u : Source) :
    sourceSpread β α b K u=momentScale β K*
      (3*pressureShift β α b*(u.1^2-u.2^2)+2*densityShift β α b*(2*u.1*u.2)) := by
  unfold sourceSpread; rw [finite_bias_matrix bp ap lt kn,finite_bias_matrix bp ap lt kn]
  unfold rotateDetector; dsimp; ring

theorem optimal_integrated_pair {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let x:=3*pressureShift β α b; let y:=2*densityShift β α b
    let u:=alignedDetector x y
    unitDetector u ∧ unitDetector (rotateDetector u) ∧
    sourceSpread β α b K u=momentScale β K*bandRadius x y ∧
    (∀z:Source,unitDetector z → |sourceSpread β α b K z|≤sourceSpread β α b K u) ∧
    measuredArea β α b K u u=momentScale β K*(x+bandRadius x y)/2 ∧
    measuredArea β α b K (rotateDetector u) (rotateDetector u)=momentScale β K*(x-bandRadius x y)/2 := by
  let x:=3*pressureShift β α b; let y:=2*densityShift β α b; let u:=alignedDetector x y
  have yp:0<y := mul_pos (by norm_num) (density_shift_positive bp lt)
  have m:0<momentScale β K := mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have U:unitDetector u := aligned_unit yp
  have val:sourceSpread β α b K u=momentScale β K*bandRadius x y := by rw [integrated_probe_span bp ap lt kn]; exact congrArg _ (aligns_traceless (x:=x) yp)
  have sum:measuredArea β α b K u u+measuredArea β α b K (rotateDetector u) (rotateDetector u)=momentScale β K*x := by
    rw [finite_bias_matrix bp ap lt kn,finite_bias_matrix bp ap lt kn]
    unfold rotateDetector; dsimp; unfold unitDetector at U; unfold x
    linear_combination (norm:=ring) (3*momentScale β K*pressureShift β α b)*U
  refine ⟨U,(rotation_unit U).1,val,?_,?_,?_⟩
  · intro z zu; rw [val,integrated_probe_span bp ap lt kn,abs_mul,abs_of_pos m]
    exact mul_le_mul_of_nonneg_left (pure_span_bound x y zu) m.le
  · unfold sourceSpread at val; linarith only [val,sum]
  · unfold sourceSpread at val; linarith only [val,sum]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
