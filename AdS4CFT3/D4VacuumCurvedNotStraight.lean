import AdS4CFT3.D4VacuumEnhancedVelocity

/-! # A true velocity which is obstructed along its affine line

At an occupied two-color stack the vanishing quartic characterizes the
tangent velocities of *all* exact differentiable vacuum paths, not just
straight vacuum rays. A skew longitudinal gauge motion and a noncentral
transverse Hermitian displacement do not commute. Their combination gives
an actual curve and has zero Hessian and quartic, but every nonzero point
of its straight line has positive sextic energy. -/
noncomputable section
namespace AdS4CFT3.D4VacuumCurvedNotStraight
open Matrix
open ABJM (ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field raw quadratic)
open D4VacuumEnhancedCommutators (axis Relations)
open D4VacuumFlatDirectionOrders (quartic)
open D4VacuumTangentCone (IsVelocity)
def K : ColorMatrix 2:=!![0,1;-1,0]
def P : ColorMatrix 2:=!![1,0;0,0]
def Z : Field 2:=fun a=>if a=0 then K else if a=1 then P else 0
theorem skew : star K= -K := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [K,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
theorem hermitian : star P=P := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]

theorem relations : Relations Z := by
  constructor
  · intro i j hi hj
    by_cases h:i=1 <;> by_cases k:j=1 <;> simp [Z,hi,hj,h,k,Commute,SemiconjBy]
  · intro i j hi hj
    by_cases h:i=1 <;> by_cases k:j=1 <;> simp [Z,hi,hj,h,k,hermitian,Commute,SemiconjBy]
  · intro i hi;simp [Z,skew,Commute,SemiconjBy]
theorem integrated : IsVelocity (axis 2) Z :=
  (D4VacuumEnhancedVelocity.complete Z).mpr relations
theorem fourth_zero : quartic (axis 2) Z=0 :=
  (D4VacuumEnhancedCommutators.quartic_flat Z).mpr relations

/-- The raw bracket K P† P-P P† K has upper-right entry -1.
This component is evaluated before trace projection. The archive proves
that the entire projected potential vanishes iff *every* raw bracket does. -/
theorem obstruction : raw Z 1 0 1 0 1= -1 := by
  norm_num [raw,ABJM.threeBracket,Z,K,P,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
theorem sixth_positive : 0<normalizedPotential Z := by
  have hn:normalizedPotential Z≠0:=by
    intro h;have z:raw Z=0:=(D4VacuumMatterVariation.raw_zero Z).mp h
    have u:=congrArg (fun T:D4VacuumMatterVariation.Tensor 2=>T 1 0 1 0 1) z
    change raw Z 1 0 1 0 1=0 at u
    rw [obstruction] at u;norm_num at u
  apply lt_of_le_of_ne _ hn.symm
  rw [D4VacuumMatterVariation.actual_potential];apply D4VacuumMatterVariation.size_nonnegative
theorem exact_straight (t:ℝ) : normalizedPotential (axis 2+t • Z)=t^6*normalizedPotential Z :=
  D4VacuumFlatDirectionOrders.sixth_exact (D4VacuumEnhancedCommutators.axis_vac 2)
    (D4VacuumEnhancedCommutators.all_quadratic_zero Z) fourth_zero t
theorem straight_fails {t:ℝ} (h:t≠0) : 0<normalizedPotential (axis 2+t • Z) := by
  rw [exact_straight];exact mul_pos (by positivity) sixth_positive

/-- A certificate that the two notions of a tangent test are genuinely
different in the actual ABJM scheme at finite color. -/
theorem strict_difference : IsVelocity (axis 2) Z ∧ (∀t:ℝ,t≠0 → 0<normalizedPotential (axis 2+t • Z)) :=
  ⟨integrated,@straight_fails⟩

end AdS4CFT3.D4VacuumCurvedNotStraight
#print axioms AdS4CFT3.D4VacuumCurvedNotStraight.strict_difference
