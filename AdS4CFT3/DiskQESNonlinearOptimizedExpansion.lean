import AdS4CFT3.DiskQESNonlinearExactMinimum

/-!
# Exact optimized entropy and the first nonlinear geometric correction

The Legendre value of the true disk area at fixed imposed entropy
shape current is explicitly integrated. This yields an exact
all-subcritical-coupling answer for the affine source model. Its
next geometric displacement term is O((4G/L²)^3), with strictly
negative coefficient for nonzero source. It is not the full higher-loop
entropy: nonlinear matter entropy and metric corrections are separate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

def regularEnergy (j : ℝ→ℝ) (t : ℝ) := -tailSource j t*slope j t
def optimumDensity (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  -eps*regularEnergy j t/(1+sqrt (discriminant eps j t))
def cubicDensity (eps : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  -(t^2*(regularEnergy j t)^2)/(2*(1+sqrt (discriminant eps j t))^2)

theorem regular_energy_cont {j : ℝ→ℝ} (J : Continuous j) : Continuous (regularEnergy j) := by
  unfold regularEnergy
  exact (continuous_iff_continuousAt.mpr fun t=>(tail_d J t).continuousAt).neg.mul (slope_regular J)

theorem energy_eq_radial {j : ℝ→ℝ} {t : ℝ} (T : 0<t) :
    regularEnergy j t=radialWeight t*(slope j t)^2 := by
  unfold regularEnergy
  rw [←radial_current T j]; ring

theorem source_energy_eq {j : ℝ→ℝ} {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    sourceSquare j t=t^2*regularEnergy j t := by
  rcases T.1.lt_or_eq with P|E
  · rw [energy_eq_radial P]; unfold sourceSquare radialWeight; field_simp [P.ne']
  · subst t; simp [sourceSquare,slopes_at_ends]

theorem optimum_cont {j : ℝ→ℝ} (J : Continuous j) (eps : ℝ) :
    Continuous (optimumDensity eps j) := by
  unfold optimumDensity
  exact ((regular_energy_cont J).const_mul (-eps)).div
    (continuous_const.add (continuous_sqrt.comp (discriminant_cont J eps))) (by intro t; positivity)

theorem legendre_density {j : ℝ→ℝ} {eps t : ℝ} (L : 0<eps) (H : Subcritical eps j)
    (T : t∈Ioo (0:ℝ) 1) :
    subDensity t (nonlinearSlope eps j t) 0/eps+tailSource j t*nonlinearSlope eps j t =
      optimumDensity eps j t := by
  have D:=H t (Ioo_subset_Icc_self T)
  let d:=sqrt (discriminant eps j t)
  have B : 0<d := sqrt_pos.mpr D
  have E : d^2=1-eps^2*t^2*regularEnergy j t := by
    rw [show d^2=discriminant eps j t from sq_sqrt D.le]
    unfold discriminant; rw [source_energy_eq (Ioo_subset_Icc_self T)]; ring
  unfold subDensity density
  rw [base_root,inverse_root T H]; unfold nonlinearSlope optimumDensity
  change (1/d/t^2-1/t^2)/eps+tailSource j t*(eps*slope j t/d)= -eps*regularEnergy j t/(1+d)
  have F : tailSource j t*slope j t= -regularEnergy j t := by unfold regularEnergy; ring
  rw [show tailSource j t*(eps*slope j t/d)=eps*(tailSource j t*slope j t)/d by ring,F]
  field_simp [B.ne',L.ne',T.1.ne',(by positivity : 1+d≠0)]
  nlinarith only [E]

theorem exact_optimized_value {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ}
    (L : 0<eps) (H : Subcritical eps j) :
    exactMinimum eps j=∫t in (0:ℝ)..1,optimumDensity eps j t := by
  have W:=nonlinear_fixed_ray J H
  have C : Continuous (tailSource j):=continuous_iff_continuousAt.mpr fun t=>(tail_d J t).continuousAt
  have I := (exact_area_integrable W.finite).div_const eps
  have K : IntervalIntegrable (fun t=>tailSource j t*nonlinearSlope eps j t) volume 0 1 :=
    (C.continuousOn.mul W.gradient).intervalIntegrable_of_Icc zero_le_one
  unfold exactMinimum exactRayScore
  rw [linear_work J W,←intervalIntegral.integral_div,←intervalIntegral.integral_add I K]
  apply intervalIntegral.integral_congr_uIoo
  intro t T; rw [uIoo_of_le zero_le_one] at T
  exact legendre_density L H T

theorem cubic_remainder_identity {j : ℝ→ℝ} {eps t : ℝ} (H : Subcritical eps j)
    (T : t∈Icc (0:ℝ) 1) :
    optimumDensity eps j t= -eps*regularEnergy j t/2+eps^3*cubicDensity eps j t := by
  let d:=sqrt (discriminant eps j t)
  have B : 0<d:=sqrt_pos.mpr (H t T)
  have E : d^2=1-eps^2*t^2*regularEnergy j t := by
    rw [show d^2=discriminant eps j t from sq_sqrt (H t T).le]
    unfold discriminant; rw [source_energy_eq T]; ring
  unfold optimumDensity cubicDensity
  change -eps*regularEnergy j t/(1+d)= -eps*regularEnergy j t/2+
    eps^3*(-(t^2*(regularEnergy j t)^2)/(2*(1+d)^2))
  field_simp [(by positivity : 1+d≠0)]
  linear_combination eps*regularEnergy j t*E

theorem cubic_joint_cont {j : ℝ→ℝ} (J : Continuous j) :
    Continuous (fun z:ℝ×ℝ=>cubicDensity z.1 j z.2) := by
  have C : Continuous (fun z:ℝ×ℝ=>discriminant z.1 j z.2) := by
    unfold discriminant; exact continuous_const.sub ((continuous_fst.pow 2).mul ((sourceSquare_cont J).comp continuous_snd))
  have D : Continuous (fun z:ℝ×ℝ=>regularEnergy j z.2) := (regular_energy_cont J).comp continuous_snd
  unfold cubicDensity
  exact ((continuous_snd.pow 2).mul (D.pow 2)).neg.div
    (((continuous_const.add (continuous_sqrt.comp C)).pow 2).const_mul 2) (by intro z; positivity)

theorem cubic_integral_cont {j : ℝ→ℝ} (J : Continuous j) :
    Continuous (fun eps:ℝ=>∫t in (0:ℝ)..1,cubicDensity eps j t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (cubic_joint_cont J) 0 1

theorem cubic_integral_at_zero (j : ℝ→ℝ) :
    (∫t in (0:ℝ)..1,cubicDensity 0 j t)= -(∫t in (0:ℝ)..1,t^2*(regularEnergy j t)^2)/8 := by
  unfold cubicDensity discriminant
  simp only [zero_pow (by norm_num : 2≠0),zero_mul,sub_zero,sqrt_one]
  rw [←intervalIntegral.integral_neg,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro t _; ring

theorem exact_entropy_three_orders {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ}
    (L : 0<eps) (H : Subcritical eps j) :
    exactMinimum eps j= -(eps/2)*(∫t in (0:ℝ)..1,regularEnergy j t)+
      eps^3*(∫t in (0:ℝ)..1,cubicDensity eps j t) := by
  rw [exact_optimized_value J L H]
  have I : EqOn (optimumDensity eps j)
    (fun t=> -(eps/2)*regularEnergy j t+eps^3*cubicDensity eps j t) (uIcc (0:ℝ) 1) := by
    intro t T; rw [uIcc_of_le zero_le_one] at T
    calc _= -eps*regularEnergy j t/2+eps^3*cubicDensity eps j t:=cubic_remainder_identity H T
      _=_:=by ring
  have C : Continuous (cubicDensity eps j) := by
    unfold cubicDensity
    exact ((continuous_id.pow 2).mul ((regular_energy_cont J).pow 2)).neg.div
      (((continuous_const.add (continuous_sqrt.comp (discriminant_cont J eps))).pow 2).const_mul 2) (by intro t; positivity)
  have I1 : IntervalIntegrable (fun t=> -(eps/2)*regularEnergy j t) volume 0 1 :=
    ((regular_energy_cont J).const_mul _).intervalIntegrable _ _
  have I2 : IntervalIntegrable (fun t=>eps^3*cubicDensity eps j t) volume 0 1 :=
    (C.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr I]
  rw [intervalIntegral.integral_add (f:=fun t=> -(eps/2)*regularEnergy j t) (g:=fun t=>eps^3*cubicDensity eps j t) I1 I2]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem third_order_shape_limit {j : ℝ→ℝ} (J : Continuous j) :
    Tendsto (fun eps:ℝ=>(exactMinimum eps j+(eps/2)*(∫t in (0:ℝ)..1,regularEnergy j t))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in (0:ℝ)..1,t^2*(regularEnergy j t)^2)/8)) := by
  obtain ⟨δ,D,H⟩:=exists_subcritical_interval J
  have U:=(cubic_integral_cont J).continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rw [cubic_integral_at_zero] at U
  apply U.congr'
  filter_upwards [Ioo_mem_nhdsGT D] with eps E
  have S:=H eps (by rw [abs_of_pos E.1]; exact E.2)
  rw [exact_entropy_three_orders J E.1 S]
  field_simp [E.1.ne'] <;> ring

#print axioms exact_optimized_value
#print axioms third_order_shape_limit
end AdS4CFT3.DiskQES.Nonlinear
