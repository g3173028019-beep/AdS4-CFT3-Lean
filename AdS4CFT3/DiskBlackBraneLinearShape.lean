import AdS4CFT3.DiskBlackBraneBoundaryMap

/-!
# Uniform residual of the vacuum tangent disk

The two-ended linearized solution is polynomial, including the regular
cap. Substituting its mass-scaled graph into the exact nonlinear field
produces a uniformly quadratic defect on the full closed interval.
No regularity with respect to mass is assumed.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def diskLinearHeight (t : ℝ) : ℝ := -(t^3+t^5)/8
def diskLinearCharge (t : ℝ) : ℝ := -3*(1-t^2)
def diskLinearSlope (t : ℝ) : ℝ := -(3*t^2+5*t^4)/8
def diskLinearField (t : ℝ) : ℝ×ℝ := (diskLinearSlope t,-12*t)
def tangentState (m t : ℝ) : ℝ×ℝ := (m*diskLinearHeight t,m*diskLinearCharge t)

theorem diskLinearHeight_d (t : ℝ) : HasDerivAt diskLinearHeight (diskLinearSlope t) t := by
  have D := (((hasDerivAt_id' t).fun_pow 3).fun_add ((hasDerivAt_id' t).fun_pow 5)).neg.div_const 8
  apply D.congr_deriv
  unfold diskLinearSlope; ring

theorem diskLinearHeight_integral (m t : ℝ) :
    (∫ s in (0:ℝ)..t,m*diskLinearSlope s)=m*diskLinearHeight t := by
  have C : Continuous (fun s=>m*diskLinearSlope s) := by unfold diskLinearSlope; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>(diskLinearHeight_d x).const_mul m)
    (C.intervalIntegrable _ _)]
  simp [diskLinearHeight]

theorem diskLinearCharge_primitive (m t : ℝ) :
    axisPrimitive (fun x=>m*(-12*(1-x))) (1-t)=m*diskLinearCharge t := by
  let f (x : ℝ) := (-3*m)*(x*(2-x))^2
  have D (x : ℝ) : HasDerivAt f (axisWeight x*(m*(-12*(1-x)))) x := by
    have H := ((((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 2)).fun_pow 2).const_mul (-3*m))
    apply H.congr_deriv
    unfold axisWeight; ring
  have C : Continuous (fun x=>axisWeight x*(m*(-12*(1-x)))) := by unfold axisWeight; fun_prop
  unfold axisPrimitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (C.intervalIntegrable _ _)]
  change ((-3*m)*((1-t)*(2-(1-t)))^2-(-3*m)*(0*(2-0))^2)/((1-t)*(2-(1-t)))=_
  simp only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
  by_cases H : (1-t)*(2-(1-t))=0
  · rw [H]; simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,div_zero]
    have e : 1-t^2=0 := by nlinarith
    simp [diskLinearCharge,e]
  · field_simp [H]; unfold diskLinearCharge; ring

theorem tangentState_norm {t m : ℝ} (ht : t∈Icc (0:ℝ) 1) (hm : 0≤m) :
    ‖tangentState m t‖≤3*m := by
  have ht2 := pow_le_one₀ (n:=2) ht.1 ht.2
  have ht3 := pow_le_one₀ (n:=3) ht.1 ht.2
  have ht5 := pow_le_one₀ (n:=5) ht.1 ht.2
  have h1 : |diskLinearHeight t|≤3 := by
    rw [abs_le]; unfold diskLinearHeight
    constructor <;> linarith [pow_nonneg ht.1 3,pow_nonneg ht.1 5]
  have h2 : |diskLinearCharge t|≤3 := by
    rw [abs_le]; unfold diskLinearCharge; constructor <;> linarith [sq_nonneg t]
  change max |m*diskLinearHeight t| |m*diskLinearCharge t|≤3*m
  rw [abs_mul,abs_mul,abs_of_nonneg hm,mul_comm 3 m]
  exact max_le (mul_le_mul_of_nonneg_left h1 hm) (mul_le_mul_of_nonneg_left h2 hm)

theorem tangent_field_residual : ∃ C≥0, ∀ m∈Icc (0:ℝ) tubeMass, 3*m≤1 →
    ∀ t∈Icc (0:ℝ) 1, dist (diskField m t (tangentState m t))
      (m*diskLinearSlope t,m*(-12*t))≤C*m^2 := by
  obtain ⟨K,L⟩ := uniform_coefficient_lipschitz
  refine ⟨12*(K:ℝ),by positivity,?_⟩
  intro m hm hm1 t ht
  let z := tangentState m t
  have zn : ‖z‖≤3*m := tangentState_norm ht hm.1
  have T : (t,m,z)∈vacuumTube :=
    ⟨ht,hm,by simpa only [mem_closedBall,dist_zero_right] using zn.trans hm1⟩
  have V : (t,0,(0,0))∈vacuumTube := ⟨ht,⟨le_rfl,tubeMass_pos.le⟩,mem_closedBall_self zero_le_one⟩
  have D : dist (t,m,z) (t,0,(0,0))≤3*m := by
    rw [dist_prod_same_left,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hm.1]
    exact max_le (by linarith [hm.1]) (by simpa only [show ((0:ℝ),0)=(0:ℝ×ℝ) from rfl,dist_zero_right] using zn)
  have E := (L.dist_le_mul _ T _ V).trans (mul_le_mul_of_nonneg_left D K.coe_nonneg)
  rw [vacuum_coefficients] at E
  change max |jetA (t,m,z)-t^2/8| (max |jetB (t,m,z)- -t^4| |jetC (t,m,z)- -12*t|)≤_ at E
  have E1 := (max_le_iff.mp E).1
  obtain ⟨E2,E3⟩ := max_le_iff.mp (max_le_iff.mp E).2
  have wz : |z.2|≤3*m := (norm_snd_le z).trans zn
  have eqv : t^2/8*z.2+m*(-t^4)=m*diskLinearSlope t := by
    unfold z tangentState diskLinearCharge diskLinearSlope; dsimp; ring
  change max |jetA (t,m,z)*z.2+m*jetB (t,m,z)-m*diskLinearSlope t|
    |m*jetC (t,m,z)-m*(-12*t)| ≤ _
  refine max_le ?_ ?_
  · rw [←eqv,show jetA (t,m,z)*z.2+m*jetB (t,m,z)-(t^2/8*z.2+m*-t^4)=
       (jetA (t,m,z)-t^2/8)*z.2+m*(jetB (t,m,z)- -t^4) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hm.1]
    have U := mul_le_mul E1 wz (abs_nonneg _) (mul_nonneg K.coe_nonneg (by linarith [hm.1]))
    have Q := mul_le_mul_of_nonneg_left E2 hm.1
    nlinarith
  · rw [←mul_sub,abs_mul,abs_of_nonneg hm.1]
    have U := mul_le_mul_of_nonneg_left E3 hm.1
    nlinarith [mul_nonneg K.coe_nonneg (sq_nonneg m)]

#print axioms tangent_field_residual
end AdS4CFT3.DiskThermal.BlackBrane
