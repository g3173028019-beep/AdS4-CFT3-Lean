import AdS4CFT3.DiskQESQuadraticVariation
import AdS4CFT3.DiskQESConstantSource

/-!
# Sharp generalized entropy variation for a circular CFT₃ region

The response is the global minimizer of the sourced quadratic
functional in the anchored finite-Jacobi-energy graph class, not
just an axisymmetric stationary solution. A radial source does not
source nonzero angular modes at this order. For constant source j
the displacement-dependent correction is
−π (4G/L²) j² (2 log 2−4/3), relative to the undeformed surface.
This calculation does not replace the state-dependent O(G⁰) FLM
bulk entropy evaluated on the original wedge or its renormalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES

def baseScore (j : ℝ→ℝ) := shapeScore j (displacement j) (slope j) (fun _=>0)
def capScore (j : ℝ→ℝ) (h g q : ℝ→ℝ→ℝ) := ∫φ in (0:ℝ)..2*π,shapeScore j (h φ) (g φ) (q φ)

theorem completion {j h g q : ℝ→ℝ} (J : Continuous j) (H : FixedRay h g q) :
    shapeScore j h g q-baseScore j=jacobiArea (fun t=>g t-slope j t) q := by
  let X := fun t=>quadratic t (g t) (q t)+j t*h t
  let Y := fun t=>quadratic t (slope j t) 0+j t*displacement j t
  let W := fun t=>j t*(h t-displacement j t)-tailSource j t*(g t-slope j t)
  have T : Continuous (tailSource j) := continuous_iff_continuousAt.mpr (fun t=>(tail_d J t).continuousAt)
  have B:=minimizing_ray J
  have S : IntervalIntegrable (fun t=>j t*h t) volume 0 1 := (J.continuousOn.mul H.height).intervalIntegrable_of_Icc zero_le_one
  have U : IntervalIntegrable (fun t=>j t*displacement j t) volume 0 1 := (J.mul (displacement_regular J)).intervalIntegrable _ _
  have XI : IntervalIntegrable X volume 0 1 := H.finite.add S
  have YI : IntervalIntegrable Y volume 0 1 := B.finite.add U
  have WI : IntervalIntegrable W volume 0 1 :=
    ((J.continuousOn.mul (H.height.sub B.height)).sub (T.continuousOn.mul (H.gradient.sub B.gradient))).intervalIntegrable_of_Icc zero_le_one
  have P : EqOn (fun t=>X t-Y t-W t) (fun t=>quadratic t (g t-slope j t) (q t)) (uIoo (0:ℝ) 1) := by
    intro t T; rw [uIoo_of_le zero_le_one] at T
    have K:=pointwise_completion (j:=j) T.1 (h t) (g t) (q t)
    dsimp [X,Y,W]; linarith only [K]
  have F:=intervalIntegral.integral_congr_uIoo (μ:=volume) P
  rw [intervalIntegral.integral_sub (XI.sub YI) WI,intervalIntegral.integral_sub XI YI] at F
  change (∫ t in (0:ℝ)..1,X t)-(∫t in (0:ℝ)..1,Y t)-(∫t in (0:ℝ)..1,W t)=_ at F
  have ww : (∫t in (0:ℝ)..1,W t)=0 := bulk_work_cancel J H
  rw [ww,sub_zero] at F
  unfold X Y at F
  rw [intervalIntegral.integral_add H.finite S,intervalIntegral.integral_add B.finite U] at F
  exact F

theorem shape_minimum {j h g q : ℝ→ℝ} (J : Continuous j) (H : FixedRay h g q) : baseScore j≤shapeScore j h g q := by
  apply sub_nonneg.mp; rw [completion J H]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t T=>quadratic_nonneg T _ _)

theorem all_angles_minimum {j : ℝ→ℝ} (J : Continuous j) {h g q : ℝ→ℝ→ℝ}
    (H : ∀φ∈Icc (0:ℝ) (2*π),FixedRay (h φ) (g φ) (q φ))
    (I : IntervalIntegrable (fun φ=>shapeScore j (h φ) (g φ) (q φ)) volume 0 (2*π)) :
    2*π*baseScore j≤capScore j h g q := by
  have F:=intervalIntegral.integral_mono_on (f:=fun _=>baseScore j) (a:=(0:ℝ)) (b:=2*π) (by positivity)
    intervalIntegrable_const I (fun φ F=>shape_minimum J (H φ F))
  simpa [capScore,smul_eq_mul] using F

theorem optimized_value {j : ℝ→ℝ} (J : Continuous j) :
    baseScore j= -jacobiArea (slope j) (fun _=>0) := by
  have F:=completion J flat_ray
  have Z : shapeScore j (fun _=>0) (fun _=>0) (fun _=>0)=0 := by simp [shapeScore,jacobiArea,quadratic]
  rw [Z,zero_sub] at F
  have E : jacobiArea (fun t=>0-slope j t) (fun _=>0)=jacobiArea (slope j) (fun _=>0) := by
    unfold jacobiArea; apply intervalIntegral.integral_congr; intro t _
    simp [quadratic]
  rw [E] at F; linarith only [F]

theorem constant_minimum (j : ℝ) :
    baseScore (fun _=>j)= -(j^2*susceptibility/2) := by
  rw [optimized_value continuous_const]; unfold jacobiArea
  congr 1
  calc
    (∫t in (0:ℝ)..1,quadratic t (slope (fun _=>j) t) 0)=
      ∫t in (0:ℝ)..1, (radialWeight t*(slope (fun _=>j) t)^2)/2 := by
        apply intervalIntegral.integral_congr; intro t _; simp [quadratic]
    _=_ := by rw [intervalIntegral.integral_div,normalized_radial_energy]

def qesShapeTerm (L G : ℝ) (j : ℝ→ℝ) := (4*G/L^2)*(2*π)*baseScore j

theorem constant_entropy_reduction (L G j : ℝ) :
    qesShapeTerm L G (fun _=>j)= -π*(4*G/L^2)*j^2*(2*log 2-4/3) := by
  unfold qesShapeTerm; rw [constant_minimum]; unfold susceptibility; ring

theorem strict_lowering {L G j : ℝ} (lp : 0<L) (gp : 0<G) (nz : j≠0) :
    qesShapeTerm L G (fun _=>j)<0 := by
  rw [constant_entropy_reduction]; change -π*(4*G/L^2)*j^2*susceptibility<0
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos)
    (div_pos (mul_pos (by norm_num) gp) (sq_pos_of_pos lp))) (sq_pos_of_ne_zero nz)) susceptibility_pos

#print axioms completion
#print axioms all_angles_minimum
#print axioms constant_entropy_reduction
end AdS4CFT3.DiskQES
