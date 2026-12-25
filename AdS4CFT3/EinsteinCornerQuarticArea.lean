import AdS4CFT3.EinsteinCornerQuarticAreaCore

/-!
# The first non-leading integrated Einstein corner area coefficient

The inverse-square Cauchy measure is integrable, including its full
tail; its half-line integral is π/4 by an actual primitive. Thus the
result −7π/32 is an integrated coefficient in inverse turning height,
not simply a Taylor coefficient of the pointwise angular density.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def cauchySecond (y : ℝ) := 1/baseSq y^2

theorem second_le_first (y : ℝ) : cauchySecond y≤(1+y^2)⁻¹ := by
  have a:=base_strict y; have b:=base_at_least_one y
  unfold cauchySecond; rw [one_div]; apply inv_anti₀ a
  nlinarith only [mul_le_mul_of_nonneg_left b a.le]

theorem cauchySecond_int : Integrable cauchySecond := by
  apply integrable_inv_one_add_sq.mono' (show Measurable cauchySecond by unfold cauchySecond baseSq; fun_prop).aestronglyMeasurable
  apply ae_of_all _; intro y
  rw [Real.norm_of_nonneg (show 0≤cauchySecond y by unfold cauchySecond; positivity)]
  exact second_le_first y

theorem full_second_moment : (∫y in Ioi (0:ℝ),cauchySecond y)=π/4 := by
  let f:=fun y:ℝ=>(arctan y+y/baseSq y)/2
  have J (y : ℝ) : HasDerivAt f (cauchySecond y) y := by
    have d:=(((hasDerivAt_id' y).fun_pow 2).const_add 1)
    apply (((hasDerivAt_arctan' y).fun_add ((hasDerivAt_id' y).fun_div d (base_strict y).ne')).div_const 2).congr_deriv
    unfold cauchySecond baseSq; field_simp [(base_strict y).ne'] <;> ring
  have r : Tendsto (fun y:ℝ=>y/baseSq y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with y Y; exact div_nonneg Y (base_strict y).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with y Y
      rw [←one_div,div_le_div_iff₀ (base_strict y) Y]; unfold baseSq; nlinarith
  have L:=(tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add r
  have F : Tendsto f atTop (𝓝 (π/4)) := by simpa only [add_zero,div_div,show (2:ℝ)*2=4 by norm_num] using L.div_const 2
  have W:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun y (_:y∈Ici (0:ℝ))=>J y) cauchySecond_int.integrableOn F
  simpa [f,baseSq] using W

theorem integrated_second {F : ℝ→ℝ→ℝ} {v C : ℝ}
    (meas : ∀u,Measurable (F u))
    (bound : ∀ᶠ u in 𝓝[>] (0:ℝ),∀y,|F u y|≤C*cauchySecond y)
    (point : ∀y,Tendsto (fun u=>F u y) (𝓝[>] (0:ℝ)) (𝓝 (v*cauchySecond y))) :
    Tendsto (fun u=>∫y in Ioi (0:ℝ),F u y) (𝓝[>] (0:ℝ)) (𝓝 (v*(π/4))) := by
  have D : Tendsto (fun u=>∫y in Ioi (0:ℝ),F u y) (𝓝[>] (0:ℝ)) (𝓝 (∫y in Ioi (0:ℝ),v*cauchySecond y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>C*cauchySecond y)
    · exact Eventually.of_forall (fun u=>(meas u).aestronglyMeasurable)
    · filter_upwards [bound] with u B; exact ae_of_all _ (fun y=>by rw [Real.norm_eq_abs]; exact B y)
    · exact (cauchySecond_int.const_mul _).integrableOn
    · exact ae_of_all _ point
  rwa [integral_const_mul,full_second_moment] at D

def areaCorrection (u y : ℝ) := secondArea (scaledMass u y)*cauchySecond y

theorem true_second_area {u : ℝ} (p : 0<u) :
    ((∫y in Ioi (0:ℝ),areaCore u y)-π/4)/u^2=∫y in Ioi (0:ℝ),areaCorrection u y := by
  let v:=fun y:ℝ=>(1/2:ℝ)/baseSq y
  have V : Integrable v := by simpa only [v,div_eq_mul_inv,baseSq] using integrable_inv_one_add_sq.const_mul (1/2:ℝ)
  have M : Measurable (areaCorrection u) := by unfold areaCorrection secondArea reducedArea rootDensity scaledMass cauchySecond baseSq; fun_prop
  have B (y : ℝ) : |areaCorrection u y|≤2*cauchySecond y := by
    have t:=cauchySecond_int
    unfold areaCorrection; rw [abs_mul,abs_of_nonneg (show 0≤cauchySecond y by unfold cauchySecond; positivity)]
    exact mul_le_mul_of_nonneg_right (second_dominated (scaled_nonnegative u y)) (by unfold cauchySecond; positivity)
  have I : Integrable (areaCorrection u) := (cauchySecond_int.const_mul 2).mono' M.aestronglyMeasurable
    (ae_of_all _ fun y=>by rw [Real.norm_eq_abs]; exact B y)
  have E (y : ℝ) : areaCore u y=v y+u^2*areaCorrection u y := by
    rw [exact_second_area]; unfold v areaCorrection cauchySecond; ring
  have J : (∫y in Ioi (0:ℝ),v y)=π/4 := by
    unfold v baseSq; simp_rw [div_eq_mul_inv]; rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]; ring
  simp_rw [E]; rw [integral_add V.integrableOn ((I.const_mul (u^2)).integrableOn),J,integral_const_mul]
  field_simp [p.ne'] <;> ring

theorem quartic_height_area :
    Tendsto (fun u:ℝ=>((∫y in Ioi (0:ℝ),areaCore u y)-π/4)/u^2) (𝓝[>] (0:ℝ)) (𝓝 (-7*π/32)) := by
  have U : ∀y,ContinuousAt (fun u=>areaCorrection u y) 0 := by
    intro y; have a:=base_strict y
    unfold areaCorrection secondArea reducedArea rootDensity scaledMass
    fun_prop (disch:=first | positivity | simp [a.ne'])
  have E : ∀y,areaCorrection 0 y=(-7/8:ℝ)*cauchySecond y := by intro y; simp [areaCorrection,scaledMass,reduced_zero]
  have M (u : ℝ) : Measurable (areaCorrection u) := by unfold areaCorrection secondArea reducedArea rootDensity scaledMass cauchySecond baseSq; fun_prop
  have L:=integrated_second (v:= -7/8) (C:=2) M (Eventually.of_forall (fun u y=>by
    unfold areaCorrection; rw [abs_mul,abs_of_nonneg (show 0≤cauchySecond y by unfold cauchySecond; positivity)]
    exact mul_le_mul_of_nonneg_right (second_dominated (scaled_nonnegative u y)) (by unfold cauchySecond; positivity)))
    (fun y=>(E y) ▸ (U y).continuousWithinAt.tendsto)
  rw [show (-7/8:ℝ)*(π/4)= -7*π/32 by ring] at L
  apply L.congr'; filter_upwards [self_mem_nhdsWithin] with u (p:0<u) using (true_second_area p).symm

#print axioms full_second_moment
#print axioms quartic_height_area
end AdS4CFT3.EinsteinCorner
