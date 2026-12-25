import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Vanishing axis integral for retarded functions decaying quadratically

This is the contour step of the static spectral budget. Three sides of
a right half-plane rectangle are bounded by O(1/R), all without using a
principal value. The imaginary axis is kept on the physical boundary.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.Rectangle

def point (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

@[simp] theorem point_re (x y : ℝ) : (point x y).re=x := by simp [point]
@[simp] theorem point_im (x y : ℝ) : (point x y).im=y := by simp [point]

theorem point_norm_x (x y : ℝ) : |x|≤‖point x y‖ := by simpa using Complex.abs_re_le_norm (point x y)
theorem point_norm_y (x y : ℝ) : |y|≤‖point x y‖ := by simpa using Complex.abs_im_le_norm (point x y)

def QuadraticTail (F : ℂ → ℂ) (C B : ℝ) : Prop :=
  ∀ z:ℂ, 0≤z.re → B≤‖z‖ → ‖F z‖≤C/‖z‖^2

theorem axis_integrable {F : ℂ → ℂ} {C B : ℝ} (cn : 0≤C)
    (cont : Continuous (fun y:ℝ=>F (point 0 y))) (tail : QuadraticTail F C B) :
    Integrable (fun y:ℝ=>F (point 0 y)) := by
  let b:=max 1 B
  let G:=fun y:ℝ=>(1+y^2)*‖F (point 0 y)‖
  have Gc : Continuous G := (continuous_const.add (continuous_id.pow 2)).mul cont.norm
  obtain ⟨K,H⟩:=isCompact_Icc.bddAbove_image (K:=Icc (-b) b) Gc.continuousOn
  let M:=max K (2*C)
  have bound (y:ℝ) : G y≤M := by
    by_cases h:|y|≤b
    · exact (H (mem_image_of_mem G (abs_le.mp h))).trans (le_max_left _ _)
    · have gt:=lt_of_not_ge h
      have ys : 1≤y^2 := by
        have p : 1≤|y| := (le_max_left 1 B).trans gt.le
        nlinarith only [sq_abs y,p,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) p]
      have eq : ‖point 0 y‖=|y| := by simp [point,Real.norm_eq_abs]
      have w:=tail (point 0 y) (by simp) ((le_max_right 1 B).trans (gt.le.trans_eq eq.symm))
      rw [eq,sq_abs] at w
      have mul:‖F (point 0 y)‖*y^2≤C := (le_div_iff₀ (by linarith : 0<y^2)).mp w
      have a:=mul_le_mul_of_nonneg_left ys (norm_nonneg (F (point 0 y)))
      apply le_trans _ (le_max_right K (2*C))
      unfold G; nlinarith only [mul,a]
  apply (integrable_inv_one_add_sq.const_mul M).mono' cont.aestronglyMeasurable
  apply ae_of_all; intro y
  rw [←div_eq_mul_inv]; apply (le_div_iff₀ (by positivity)).mpr
  simpa only [G,mul_comm] using bound y

private theorem edge {F : ℂ → ℂ} {C B R : ℝ} (cn : 0≤C) (tail : QuadraticTail F C B)
    (rb : B≤R) (rp : 0<R) {z : ℂ} (h : 0≤z.re) (n : R≤‖z‖) : ‖F z‖≤C/R^2 :=
  (tail z h (rb.trans n)).trans (div_le_div_of_nonneg_left cn (sq_pos_of_pos rp) ((sq_le_sq₀ rp.le (norm_nonneg _)).mpr n))

theorem rectangle_bound {F : ℂ → ℂ} {C B R : ℝ} (cn : 0≤C) (tail : QuadraticTail F C B)
    (hd : DifferentiableOn ℂ F {z:ℂ | 0≤z.re}) (rb : B≤R) (rp : 0<R) :
    ‖∫ y in -R..R,F (point 0 y)‖≤4*C/R := by
  let bot:=∫ x in (0:ℝ)..R,F (point x (-R))
  let top:=∫ x in (0:ℝ)..R,F (point x R)
  let right:=∫ y in -R..R,F (point R y)
  let axis:=∫ y in -R..R,F (point 0 y)
  have bd (y:ℝ) (e:|y|=R) : ‖∫x in (0:ℝ)..R,F (point x y)‖≤C/R := by
    have d:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=R)
      (f:=fun x:ℝ=>F (point x y)) (C:=C/R^2) (fun x h=>by
        rw [uIoc_of_le rp.le] at h
        exact edge cn tail rb rp (by simpa using h.1.le) (e ▸ point_norm_y x y))
    rw [sub_zero,abs_of_pos rp] at d
    exact d.trans_eq (by field_simp [rp.ne'])
  have br:‖right‖≤2*C/R := by
    have d:=intervalIntegral.norm_integral_le_of_norm_le_const (a:= -R) (b:=R) (f:=fun y:ℝ=>F (point R y))
      (C:=C/R^2) (fun y _=>edge cn tail rb rp (by simpa using rp.le)
        (by simpa only [abs_of_pos rp] using point_norm_x R y))
    rw [abs_of_nonneg (by linarith : 0≤R- -R)] at d
    exact d.trans_eq (by field_simp [rp.ne']; ring)
  have H:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (point 0 (-R)) (point R R)
    (hd.mono (fun z h=>by
      have e:=h.1; simp only [point_re,uIcc_of_le rp.le] at e; exact e.1))
  simp only [point_re,point_im,smul_eq_mul] at H
  change bot-top+I*right-I*axis=0 at H
  have eq:I*axis=bot-top+I*right := (sub_eq_zero.mp H).symm
  have b : ‖axis‖≤‖bot‖+‖top‖+‖right‖ := by
    calc ‖axis‖=‖I*axis‖ := by simp
         _=‖bot-top+I*right‖ := congrArg norm eq
         _≤‖bot-top‖+‖I*right‖ := norm_add_le ..
         _≤_ := by rw [norm_mul,norm_I,one_mul]; exact add_le_add (norm_sub_le bot top) (le_refl ‖right‖)
  calc ‖axis‖≤‖bot‖+‖top‖+‖right‖ := b
       _≤C/R+C/R+2*C/R := add_le_add (add_le_add (bd (-R) (by simp [abs_of_pos rp])) (bd R (abs_of_pos rp))) br
       _=4*C/R := by ring

/-- Absolute convergence and the boundary integral, not just decay of an
arbitrarily chosen semicircular arc. -/
theorem vanishing {F : ℂ → ℂ} {C B : ℝ} (cn : 0≤C) (tail : QuadraticTail F C B)
    (hd : DifferentiableOn ℂ F {z:ℂ | 0≤z.re}) :
    Integrable (fun y:ℝ=>F (point 0 y)) ∧ (∫y:ℝ,F (point 0 y))=0 := by
  have c:Continuous (fun y:ℝ=>point 0 y) := by unfold point; fun_prop
  have cont:Continuous (fun y:ℝ=>F (point 0 y)) :=
    hd.continuousOn.comp_continuous c (fun y=>by change 0≤(point 0 y).re; simp)
  have integ:=axis_integrable cn cont tail
  have L:=intervalIntegral_tendsto_integral (μ:=volume) integ tendsto_neg_atTop_atBot tendsto_id
  have T:Tendsto (fun R:ℝ=>4*C/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.const_mul (4*C))
  have M:Tendsto (fun R:ℝ=>∫y in -R..R,F (point 0 y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ T
    filter_upwards [eventually_ge_atTop B,eventually_gt_atTop (0:ℝ)] with R rb rp
    exact rectangle_bound cn tail hd rb rp
  exact ⟨integ,tendsto_nhds_unique L M⟩

end AdS4CFT3.Planar.Hydro.Spectral.Rectangle
