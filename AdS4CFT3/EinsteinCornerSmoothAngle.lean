import AdS4CFT3.EinsteinCornerOpeningMeasure

/-! # Integrated corner angle from the physical traded measure
The narrow Cauchy peak has full finite mass. Its explicitly derived
regular remainder is dominated before the smooth-angle limit. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

theorem peak_L1 {u : ℝ} (P : 0<u) : Integrable (peak u) := by
  simp_rw [show peak u=(fun y=>u⁻¹*(1+(u⁻¹*y)^2)⁻¹) by funext y; exact peak_form P y]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero P.ne')).const_mul _

theorem peak_mass {u : ℝ} (P : 0<u) : (∫y in Ioi (0:ℝ),peak u y)=π/2 := by
  simp_rw [peak_form P]; rw [integral_const_mul]
  have I:=integral_comp_mul_left_Ioi (fun y:ℝ=>(1+y^2)⁻¹) 0 (inv_pos.mpr P)
  simp only [mul_zero,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero,inv_inv,smul_eq_mul] at I
  rw [I]; field_simp [P.ne']

theorem angleCore_meas (u : ℝ) : Measurable (angleCore u) := by
  unfold angleCore damping densityU radialSq; fun_prop

theorem angleCore_L1 (u : ℝ) : Integrable (angleCore u) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' (angleCore_meas u).aestronglyMeasurable
  exact ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_pos (angleCore_range _ _).1]; exact (angleCore_range u y).2

theorem peak_subtraction {u : ℝ} (P : 0<u) (y : ℝ) :
    peak u y*damping u y=peak u y-u*angleCore u y := by
  have H : 0<radialSq u y := by unfold radialSq; positivity
  unfold peak; field_simp [H.ne']
  linear_combination (norm:=ring_nf) -rational_angle u y

theorem opening_deficit {u : ℝ} (P : 0<u) :
    (π-opening u)/u=2*∫y in Ioi (0:ℝ),angleCore u y := by
  unfold opening; simp_rw [peak_subtraction P]
  rw [integral_sub (peak_L1 P).integrableOn ((angleCore_L1 u).const_mul u).integrableOn,
    peak_mass P,integral_const_mul]
  field_simp [P.ne']; ring

theorem angleCore_zero (y : ℝ) : angleCore 0 y=(1+y^2)⁻¹ := by
  have B : 0<1+y^2 := by positivity
  have F : damping 0 y=(1+y^2)⁻¹ := by simp [damping,densityU,radialSq,B.ne',one_div]
  unfold angleCore; rw [F]; simp only [radialSq,zero_pow (by decide : (2:ℕ)≠0),zero_add,add_zero]
  have D : 1+(1+y^2)⁻¹≠0 := by positivity
  field_simp [B.ne',D] <;> ring

theorem smooth_deficit :
    Tendsto (fun u=>(π-opening u)/u) (𝓝[>] (0:ℝ)) (𝓝 π) := by
  have C : Tendsto (fun u:ℝ=>∫y in Ioi (0:ℝ),angleCore u y) (𝓝[>] 0)
      (𝓝 (∫y in Ioi (0:ℝ),angleCore 0 y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y:ℝ=>2*(1+y^2)⁻¹)
    · exact Eventually.of_forall fun u=>(angleCore_meas u).aestronglyMeasurable
    · exact Eventually.of_forall fun u=>ae_of_all _ fun y=>by
        rw [Real.norm_eq_abs,abs_of_pos (angleCore_range _ _).1]; exact (angleCore_range u y).2
    · exact integrable_inv_one_add_sq.integrableOn.const_mul 2
    · apply ae_of_all _; intro y; apply ContinuousAt.continuousWithinAt; unfold angleCore damping densityU radialSq
      fun_prop (disch:=first | positivity | exact (by have P:=densityU_pos (0:ℝ) y; positivity))
  simp_rw [angleCore_zero] at C; rw [integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero] at C
  have R:=C.const_mul (2:ℝ); rw [show 2*(π/2)=π by ring] at R
  apply R.congr'; filter_upwards [self_mem_nhdsWithin] with u (P:0<u) using (opening_deficit P).symm

#print axioms peak_mass
#print axioms smooth_deficit
end AdS4CFT3.EinsteinCorner
