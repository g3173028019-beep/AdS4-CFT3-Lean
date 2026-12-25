import AdS4CFT3.EinsteinCornerSmoothArea

/-!
# Finite physical Poincaré cutoff on each wedge ray

The ray begins at ρ=ε/H, not ρ=0. At x=ρ/ε≥1/H the allowed y-end
is √(x²−1/H²); replacing this by x directly gives an incorrect
finite part. The angular area actually integrated to that end has
a bounded remainder after subtracting x, and that remainder tends
to minus the full Einstein defect integral as x→∞.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.EinsteinCorner

def endpoint (a x : ℝ) := sqrt (x^2-a^2)
def ray (H x : ℝ) := ∫y in 0..endpoint H⁻¹ x,angularArea H y

theorem endpoint_geometry {a x : ℝ} (P : 0≤a) (X : a≤x) :
    x-a≤endpoint a x ∧ endpoint a x≤x ∧ endpoint a x^2=x^2-a^2 := by
  have Q : a^2≤x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr X) (add_nonneg (P.trans X) P)]
  have F : endpoint a x^2=x^2-a^2 := sq_sqrt (sub_nonneg.mpr Q)
  have N : 0≤endpoint a x := sqrt_nonneg _
  refine ⟨?_,?_,F⟩
  · apply (sq_le_sq₀ (sub_nonneg.mpr X) N).mp; rw [F]
    nlinarith only [mul_nonneg P (sub_nonneg.mpr X)]
  · apply (sq_le_sq₀ N (P.trans X)).mp; linarith only [F,sq_nonneg a]

theorem actual_boundary {H x : ℝ} (P : 0<H) (X : H⁻¹≤x) :
    height H (endpoint H⁻¹ x)=1/x := by
  have t:=endpoint_geometry (inv_pos.mpr P).le X
  have Z := height_law P (endpoint H⁻¹ x)
  have xp : 0<x := (inv_pos.mpr P).trans_le X
  apply (sq_eq_sq₀ Z.1.le (one_div_nonneg.mpr xp.le)).mp
  rw [div_pow,one_pow,eq_div_iff (pow_ne_zero 2 xp.ne')]
  have E:=Z.2
  rw [mul_pow,t.2.2] at E
  field_simp [P.ne'] at E
  apply (mul_right_cancel₀ (pow_ne_zero 2 P.ne'))
  linear_combination (norm:=ring_nf) E

theorem endpoint_top {a : ℝ} (P : 0≤a) : Tendsto (endpoint a) atTop atTop := by
  apply tendsto_atTop.2; intro b
  filter_upwards [eventually_ge_atTop (max a (b+a))] with x X
  have h:=endpoint_geometry P ((le_max_left _ _).trans X)
  linarith only [h.1,(le_max_right a (b+a)).trans X]

theorem endpoint_difference {a : ℝ} (P : 0<a) :
    Tendsto (fun x=>endpoint a x-x) atTop (𝓝 0) := by
  have J : Tendsto (fun x:ℝ=>x+endpoint a x) atTop atTop :=
    tendsto_atTop.2 (fun b=> (eventually_ge_atTop b).mono fun x X=>le_add_of_le_of_nonneg X (sqrt_nonneg _))
  have V:=(tendsto_inv_atTop_zero.comp J).const_mul (-a^2); rw [mul_zero] at V
  apply V.congr'; filter_upwards [eventually_ge_atTop a] with x X
  have o:=endpoint_geometry P.le X
  have Z : x+endpoint a x≠0 := (add_pos_of_pos_of_nonneg (P.trans_le X) (sqrt_nonneg _)).ne'
  change -a^2*(x+endpoint a x)⁻¹=_
  rw [←div_eq_mul_inv,div_eq_iff Z]; nlinarith only [o.2.2]

theorem defect_positive {H : ℝ} (P : 0<H) (y : ℝ) : 0<1-angularArea H y := by
  rw [same_density P,rational_density]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr P)) (core_pos _ _)

theorem area_continuous (H : ℝ) : Continuous (angularArea H) := by
  unfold angularArea; fun_prop (disch:=first | positivity | intro y; positivity)

theorem ray_decomposed (H x : ℝ) :
    ray H x=endpoint H⁻¹ x-(∫y in 0..endpoint H⁻¹ x,1-angularArea H y) := by
  unfold ray; rw [intervalIntegral.integral_sub intervalIntegrable_const ((area_continuous H).intervalIntegrable _ _)]
  simp

theorem bound_ray {H x : ℝ} (P : 0<H) (X : H⁻¹≤x) :
    |ray H x-x|≤H⁻¹+finitePart H := by
  let Y:=endpoint H⁻¹ x
  have E:=endpoint_geometry (inv_pos.mpr P).le X
  have y0 : 0≤Y := sqrt_nonneg _
  have p :=fun y=> (defect_positive P y).le
  have Q : 0≤∫y in (0:ℝ)..Y,1-angularArea H y := intervalIntegral.integral_nonneg y0 (fun y _=>p y)
  have R : (∫y in (0:ℝ)..Y,1-angularArea H y)≤finitePart H := by
    rw [intervalIntegral.integral_of_le y0]
    exact setIntegral_mono_set (area_L1 P).integrableOn (ae_of_all _ p) (Eventually.of_forall (fun _ h=>h.1))
  rw [ray_decomposed,abs_of_nonpos (show endpoint H⁻¹ x-(∫y in 0..Y,1-angularArea H y)-x≤0 by linarith only [E.2.1,Q])]
  linarith only [E.1,R]

theorem ray_asymptote {H : ℝ} (P : 0<H) :
    Tendsto (fun x=>ray H x-x) atTop (𝓝 (-finitePart H)) := by
  have A:=intervalIntegral_tendsto_integral_Ioi 0 (area_L1 P).integrableOn (endpoint_top (inv_pos.mpr P).le)
  have C:=(endpoint_difference (inv_pos.mpr P)).sub A
  rw [zero_sub] at C
  apply C.congr; intro x; rw [ray_decomposed]; ring

theorem ray_continuous (H : ℝ) : Continuous (ray H) :=
  (intervalIntegral.continuous_primitive (area_continuous H).intervalIntegrable 0).comp
    ((continuous_id.pow 2).sub continuous_const).sqrt

#print axioms actual_boundary
#print axioms ray_asymptote
end AdS4CFT3.EinsteinCorner
