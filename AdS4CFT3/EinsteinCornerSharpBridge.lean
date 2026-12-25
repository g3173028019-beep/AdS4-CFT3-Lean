import AdS4CFT3.EinsteinCornerSharpScaling

/-!
# The same constant controls the sharp area and the sharp angle

The two blow-up integrands are not equal pointwise. Their difference
is the total derivative of x(√(1+1/(1+x²))−1), whose boundary values
vanish at both ends. This identity, including its full half-line
boundary term, prevents an artificial second sharp-corner constant.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def boost (x : ℝ) := sqrt (1+1/side x)
def mismatch (x : ℝ) := x*(boost x-1)
def widthMass := ∫x in Ioi (0:ℝ),sharpAngle 0 x

theorem boost_pos (x : ℝ) : 0<boost x := by unfold boost; have a:=side_pos x; positivity
theorem boost_law (x : ℝ) : boost x^2*side x=side x+1 := by
  unfold boost; have a:=side_pos x; rw [sq_sqrt (by positivity)]; field_simp [a.ne']

theorem zero_kernels (x : ℝ) :
    tilt 0 x=1/boost x ∧ sharpAngle 0 x=1/(side x^2*boost x) := by
  have a:=side_pos x; have b:=boost_pos x
  have v:=boost_law x; have m : 0<side x+1 := by positivity
  constructor
  · apply (sq_eq_sq₀ (tilt_pos _ _).le (by positivity)).mp
    unfold tilt; rw [sq_sqrt (by positivity),div_pow]; simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add,one_pow]
    rw [div_eq_div_iff m.ne' (pow_ne_zero 2 b.ne')]; linarith only [v]
  · apply (sq_eq_sq₀ (angle_dom _ _).1.le (by positivity)).mp
    unfold sharpAngle; rw [mul_pow,sq_sqrt (by positivity)]
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add,div_pow,mul_pow,one_pow]
    field_simp [a.ne',m.ne',b.ne'] <;> linear_combination (norm:=ring_nf) v

theorem mismatch_field (x : ℝ) :
    HasDerivAt mismatch (sharpAngle 0 x-sharpDefect 0 x) x := by
  have a:=side_pos x; have b:=boost_pos x
  have s : HasDerivAt side (2*x) x := by
    apply (((hasDerivAt_id' x).fun_pow 2).const_add 1).congr_deriv; ring
  have j : HasDerivAt boost (-x/(side x^2*boost x)) x := by
    apply ((((hasDerivAt_const x (1:ℝ)).fun_div s a.ne').const_add 1).sqrt (by positivity)).congr_deriv
    change _= -x/(side x^2*sqrt (1+1/side x))
    field_simp [a.ne',(boost_pos x).ne'] <;> ring
  have e:=(hasDerivAt_id' x).fun_mul (j.sub_const 1)
  apply e.congr_deriv
  rw [(zero_kernels x).2,←defect_conjugate,(zero_kernels x).1]
  have v:=boost_law x
  field_simp [a.ne',b.ne']
  have c : side x=1+x^2:=rfl
  linear_combination (norm:=ring_nf) (side x)*v + c

theorem mismatch_rational (x : ℝ) :
    mismatch x=x/(side x*(boost x+1)) := by
  have v:=boost_law x; have a:=side_pos x; have b:=boost_pos x
  unfold mismatch; rw [eq_div_iff (mul_pos a (show 0<boost x+1 by positivity)).ne']
  linear_combination (norm:=ring_nf) x*v

theorem mismatch_vanish : Tendsto mismatch atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
    rw [mismatch_rational]; have a:=side_pos x; have b:=boost_pos x; positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    rw [mismatch_rational,←one_div]
    have a:=side_pos x; have b:=boost_pos x
    rw [div_le_div_iff₀ (mul_pos a (show 0<boost x+1 by positivity)) X]
    unfold side at a ⊢
    nlinarith only [mul_nonneg a.le b.le]

theorem kernel_integrable (F : ℝ→ℝ) (M : Measurable F) (B : ∀x,0<F x ∧ F x≤(1+x^2)⁻¹) :
    Integrable F := integrable_inv_one_add_sq.mono' M.aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_pos (B x).1]; exact (B x).2))

theorem shared_sharp_mass : (∫x in Ioi (0:ℝ),sharpDefect 0 x)=widthMass := by
  have a:=kernel_integrable _ (show Measurable (sharpAngle 0) by unfold sharpAngle side; fun_prop) (angle_dom 0)
  have b:=kernel_integrable _ (show Measurable (sharpDefect 0) by unfold sharpDefect tilt side; fun_prop) (defect_dom 0)
  have Z:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_:x∈Ici (0:ℝ))=>mismatch_field x) (a.sub b).integrableOn mismatch_vanish
  rw [integral_sub a.integrableOn b.integrableOn] at Z; simp only [mismatch,zero_mul,sub_zero] at Z
  unfold widthMass; linarith only [Z]

theorem sharp_corner (L G : ℝ) :
    Tendsto (fun h=>opening h⁻¹*coefficient L G h) (𝓝[>] (0:ℝ)) (𝓝 (L^2/G*widthMass^2)) := by
  have A:=sharp_area_limit; rw [shared_sharp_mass] at A
  have S:=(sharp_opening_limit.mul A).const_mul (L^2/(2*G))
  have E : L^2/(2*G)*((2*widthMass)*widthMass)=L^2/G*widthMass^2 := by
    by_cases z:G=0
    · simp [z]
    · field_simp [z] <;> ring
  rw [show (∫x in Ioi (0:ℝ),sharpAngle 0 x)=widthMass from rfl,E] at S
  apply S.congr'; filter_upwards [self_mem_nhdsWithin] with h (P:0<h)
  change L^2/(2*G)*(opening h⁻¹/h*(h*finitePart h))=_
  unfold coefficient; field_simp [P.ne'] <;> ring

#print axioms shared_sharp_mass
#print axioms sharp_corner
end AdS4CFT3.EinsteinCorner
