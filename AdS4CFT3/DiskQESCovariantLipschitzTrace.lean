import AdS4CFT3.DiskQESCovariantAngularMoments
import Mathlib.Analysis.BoundedVariation

/-!
# Pointwise flatness almost everywhere, not uniformly at a rim crossing

At a differentiability point the two linear errors of opposite
angular increments cancel. A local little-o modulus extends to the
whole circle by paying a quadratic tail. This gives a sublinear
physical-depth trace almost everywhere for every Lipschitz rim.
It does not falsely assign the same flatness to the cusp point itself.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskQES.ConeKernel

theorem sym_halves (b : ℝ→ℝ) (φ x d : ℝ) :
    2*symDiff b φ x=(b (φ+x)-b φ-x*d)+(b (φ+(-x))-b φ-(-x)*d) := by
  unfold symDiff; rw [←sub_eq_add_neg]; ring

theorem sym_bound {b : ℝ→ℝ} (φ x d k : ℝ)
    (P : |b (φ+x)-b φ-x*d|≤k) (N : |b (φ+(-x))-b φ-(-x)*d|≤k) :
    |symDiff b φ x|≤k := by
  have E:=abs_add_le (b (φ+x)-b φ-x*d) (b (φ+(-x))-b φ-(-x)*d)
  rw [←sym_halves,abs_mul,abs_of_pos two_pos] at E; linarith only [E,P,N]

theorem lipschitz_symmetric {b : ℝ→ℝ} {l : ℝ≥0} (L : LipschitzWith l b) (φ x : ℝ) :
    |symDiff b φ x|≤(l:ℝ)*|x| := by
  have h (z : ℝ) : |b (φ+z)-b φ|≤(l:ℝ)*|z| := by
    simpa only [Real.dist_eq,add_sub_cancel_left] using L.dist_le_mul (φ+z) φ
  apply sym_bound φ x 0
  · simpa only [mul_zero,sub_zero] using h x
  · simpa only [mul_zero,sub_zero,abs_neg] using h (-x)

theorem local_increment {b : ℝ→ℝ} {φ d η : ℝ} (D : HasDerivAt b d φ) (e : 0<η) :
    ∃δ>0,∀x,|x|<δ→|symDiff b φ x|≤η*|x| := by
  obtain ⟨δ,p,h⟩:=Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO_nhds_zero.mp D).def e)
  have B (x : ℝ) (X : |x|<δ) : |b (φ+x)-b φ-x*d|≤η*|x| := by
    have F : dist x 0<δ := by simpa only [Real.dist_eq,sub_zero] using X
    simpa only [smul_eq_mul,Real.norm_eq_abs] using h F
  refine ⟨δ,p,fun x X=>sym_bound φ x d _ (B x X) ?_⟩
  simpa only [abs_neg] using B (-x) (by simpa only [abs_neg] using X)

theorem differentiable_modulus {b : ℝ→ℝ} {l : ℝ≥0} (L : LipschitzWith l b) {φ η : ℝ}
    (D : DifferentiableAt ℝ b φ) (e : 0<η) :
    ∃A≥0,∀x,|symDiff b φ x|≤η*|x|+A*x^2 := by
  obtain ⟨δ,p,h⟩:=local_increment D.hasDerivAt e
  refine ⟨(l:ℝ)/δ,div_nonneg l.coe_nonneg p.le,?_⟩
  intro x
  by_cases X : |x|<δ
  · exact (h x X).trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg l.coe_nonneg p.le) (sq_nonneg _)))
  · have y : δ≤|x|:=le_of_not_gt X
    have W : (l:ℝ)*|x|≤((l:ℝ)/δ)*x^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ p,←sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_left y (mul_nonneg l.coe_nonneg (abs_nonneg x))]
    exact (lipschitz_symmetric L φ x).trans (W.trans (le_add_of_nonneg_left (mul_nonneg e.le (abs_nonneg _))))

theorem lipschitz_uniform_trace {b : ℝ→ℝ} {l : ℝ≥0} (L : LipschitzWith l b)
    {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (φ : ℝ) :
    |extend q b φ-b φ|≤((l:ℝ)*firstConst)*depth q := by
  have H:=modulus_trace (η:=(l:ℝ)) (A:=0) Q l.coe_nonneg le_rfl L.continuous φ
    (fun x _=>by simpa only [zero_mul,add_zero] using lipschitz_symmetric L φ x)
  simpa only [zero_mul,add_zero,mul_assoc] using H

theorem ae_flat_rim {b : ℝ→ℝ} {l : ℝ≥0} (L : LipschitzWith l b) :
    ∀ᵐ φ:ℝ,∀k>0,∃δ>0,∀q∈Ioc (0:ℝ) 1,depth q<δ→|extend q b φ-b φ|≤k*depth q := by
  filter_upwards [L.ae_differentiableAt_real] with φ D
  intro k kp
  have s : 0<secondConst := by unfold secondConst; positivity
  have c : 0<firstConst := by unfold firstConst; positivity
  let η:=k/(2*firstConst); have e : 0<η := div_pos kp (mul_pos two_pos c)
  obtain ⟨A,a,H⟩:=differentiable_modulus L D e
  let B:=A*secondConst; have bp : 0≤B := mul_nonneg a s.le
  let δ:=k/(2*(B+1)); have dp : 0<δ := div_pos kp (by positivity)
  refine ⟨δ,dp,?_⟩; intro q Q R
  have t : 0<depth q:=(foliation Q).2.2.1
  have r:=(lt_div_iff₀ (show 0<2*(B+1) by positivity)).mp R
  have u : η*firstConst=k/2 := by unfold η; field_simp [c.ne']
  have v : B*depth q≤k/2 := by linarith only [r,t]
  have E:=modulus_trace Q e.le a L.continuous φ (fun x _=>H x)
  refine E.trans ?_; change η*(firstConst*depth q)+A*(secondConst*depth q^2)≤_
  rw [←mul_assoc,u]; change k/2*depth q+A*(secondConst*depth q^2)≤k*depth q
  have J:=mul_le_mul_of_nonneg_right v t.le
  unfold B at J; nlinarith only [J]

#print axioms lipschitz_uniform_trace
#print axioms ae_flat_rim
end AdS4CFT3.DiskQES.ConeKernel
