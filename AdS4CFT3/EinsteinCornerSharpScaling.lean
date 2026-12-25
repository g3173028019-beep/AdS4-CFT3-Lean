import AdS4CFT3.EinsteinCornerOpeningAtlas

/-!
# Sharp Einstein corners: resolving the expanding part of the wedge

The area defect is spread over y∼1/H at small turning height.
The same y=x/H blow-up as for the opening angle yields regular densities
at H=0 on a fixed half-line. Uniform integrable bounds justify both
limits separately; direct fixed-y substitution in the area integral
would incorrectly give a divergent sharp coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def side (x : ℝ) := 1+x^2
def tilt (h x : ℝ) := sqrt ((h^2+side x)/(h^2+side x+1))
def sharpDefect (h x : ℝ) := 1/((h^2+side x+1)*(1+tilt h x))
def sharpAngle (h x : ℝ) := (side x)⁻¹ * sqrt (((h^2+1)/(h^2+side x))/(h^2+side x+1))

theorem side_pos (x : ℝ) : 0<side x := by unfold side; positivity
theorem side_one (x : ℝ) : 1≤side x := le_add_of_nonneg_right (sq_nonneg _)
theorem tilt_pos (h x : ℝ) : 0<tilt h x := by have S:=side_pos x; unfold tilt; positivity

theorem defect_conjugate (h x : ℝ) : 1-tilt h x=sharpDefect h x := by
  have s:=side_pos x
  have a : 0<h^2+side x+1 := by positivity
  have b : 0<1+tilt h x := by linarith only [tilt_pos h x]
  have t : tilt h x^2=(h^2+side x)/(h^2+side x+1) := sq_sqrt (by positivity)
  have r:=(eq_div_iff a.ne').mp t
  unfold sharpDefect
  rw [eq_div_iff (mul_pos a b).ne']
  linear_combination (norm:=ring_nf) -r

theorem area_blowup {h : ℝ} (P : 0<h) (x : ℝ) :
    1-angularArea h (h⁻¹*x)=sharpDefect h x := by
  rw [←defect_conjugate]; congr 1; unfold angularArea tilt; congr 1
  have w : h^2*(1+(h⁻¹*x)^2)=h^2+x^2 := by field_simp [P.ne'] <;> ring
  rw [w]; unfold side; ring

theorem angle_blowup {h : ℝ} (P : 0<h) (x : ℝ) :
    angleWeight h⁻¹ x/h=sharpAngle h x := by
  have a:=side_pos x
  have b : 0<h^2+side x := by positivity
  have c : 0<h^2+side x+1 := by positivity
  have d : 0<1+h⁻¹^2*side x := by positivity
  have e : 0<1+h⁻¹^2*(side x+1) := by positivity
  have q : profileDamp h⁻¹ x/h=sqrt (((h^2+1)/(h^2+side x))/(h^2+side x+1)) := by
    have V : 0≤profileDamp h⁻¹ x/h := div_nonneg (damping_factors _ _).1.le P.le
    apply (sq_eq_sq₀ V (sqrt_nonneg _)).mp
    rw [div_pow]; unfold profileDamp; rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    change (((1+h⁻¹^2)/(1+h⁻¹^2*side x))*(1+h⁻¹^2*(2+x^2))⁻¹)/h^2=_
    rw [show 2+x^2=side x+1 by unfold side; ring]
    field_simp [P.ne',b.ne',c.ne',d.ne',e.ne'] <;> ring
  unfold angleWeight sharpAngle; rw [mul_div_assoc,q]; rfl

theorem defect_dom (h x : ℝ) : 0<sharpDefect h x ∧ sharpDefect h x≤(1+x^2)⁻¹ := by
  have s:=side_pos x; have g:=tilt_pos h x; have k : 0<h^2+side x+1 := by positivity
  unfold sharpDefect; refine ⟨by positivity,?_⟩; rw [one_div]
  apply inv_anti₀ s
  nlinarith only [mul_nonneg k.le g.le,sq_nonneg h]

theorem angle_dom (h x : ℝ) : 0<sharpAngle h x ∧ sharpAngle h x≤(1+x^2)⁻¹ := by
  have s:=side_pos x; have b:=side_one x
  have k : 0<h^2+side x := by positivity
  have m : 0<h^2+side x+1 := by positivity
  have c : (h^2+1)/(h^2+side x)≤1 := (div_le_one k).mpr (add_le_add le_rfl b)
  have e : ((h^2+1)/(h^2+side x))/(h^2+side x+1)≤1 := (div_le_one m).mpr (by linarith only [c,k])
  unfold sharpAngle; refine ⟨by positivity,?_⟩
  exact mul_le_of_le_one_right (inv_pos.mpr s).le ((sqrt_le_iff).mpr ⟨zero_le_one,by simpa only [one_pow] using e⟩)

theorem tails_control (F : ℝ→ℝ→ℝ) (M : ∀h,Measurable (F h))
    (B : ∀h x,0<F h x ∧ F h x≤(1+x^2)⁻¹)
    (C : ∀x,ContinuousAt (fun h=>F h x) 0) :
    Tendsto (fun h=>∫x in Ioi (0:ℝ),F h x) (𝓝[>] (0:ℝ)) (𝓝 (∫x in Ioi (0:ℝ),F 0 x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x:ℝ=>(1+x^2)⁻¹)
  · exact Eventually.of_forall (fun h=>(M h).aestronglyMeasurable)
  · exact Eventually.of_forall fun h=>ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_pos (B h x).1]; exact (B h x).2
  · exact integrable_inv_one_add_sq.integrableOn
  · exact ae_of_all _ fun x=>(C x).continuousWithinAt.tendsto

theorem scaled_defect {h : ℝ} (P : 0<h) :
    h*finitePart h=∫x in Ioi (0:ℝ),sharpDefect h x := by
  have E:=integral_comp_mul_left_Ioi (fun y=>1-angularArea h y) 0 (inv_pos.mpr P)
  simp only [inv_inv,mul_zero,smul_eq_mul] at E
  unfold finitePart
  simpa only [area_blowup P] using E.symm

theorem scaled_opening {h : ℝ} (P : 0<h) :
    opening h⁻¹/h=2*∫x in Ioi (0:ℝ),sharpAngle h x := by
  rw [←atlas_matches (inv_pos.mpr P)]; unfold continuousOpening
  simp_rw [←angle_blowup P]; rw [integral_div]; ring

theorem sharp_area_limit : Tendsto (fun h=>h*finitePart h) (𝓝[>] (0:ℝ))
    (𝓝 (∫x in Ioi (0:ℝ),sharpDefect 0 x)) := by
  have R:=tails_control sharpDefect (fun h=>by unfold sharpDefect tilt side; fun_prop) defect_dom (fun x=>by
    have t : ContinuousAt (fun h=>tilt h x) 0 := by
      unfold tilt side; fun_prop (disch:=positivity)
    have P:=tilt_pos 0 x; unfold sharpDefect; have S:=side_pos x
    fun_prop (disch:=positivity))
  apply R.congr'; filter_upwards [self_mem_nhdsWithin] with h (P:0<h) using (scaled_defect P).symm

theorem sharp_opening_limit : Tendsto (fun h=>opening h⁻¹/h) (𝓝[>] (0:ℝ))
    (𝓝 (2*∫x in Ioi (0:ℝ),sharpAngle 0 x)) := by
  have R:=(tails_control sharpAngle (fun h=>by unfold sharpAngle side; fun_prop) angle_dom (fun x=>by
    unfold sharpAngle side; fun_prop (disch:=positivity))).const_mul 2
  apply R.congr'; filter_upwards [self_mem_nhdsWithin] with h (P:0<h) using (scaled_opening P).symm

#print axioms sharp_area_limit
#print axioms sharp_opening_limit
end AdS4CFT3.EinsteinCorner
