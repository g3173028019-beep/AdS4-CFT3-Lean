import AdS4CFT3.DiskBlackBraneAxisChart
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The removable Volterra kernel at the smooth axis

For inward coordinate x=1−t the divergence weight is w(x)=x(2−x).
The primitive A(f,x)=(∫₀ˣ w(s)f(s)ds)/w(x), with value zero at the
axis, is continuous there and costs at most x times the sup norm.
The same sharp-in-scale estimate holds for differences; this is the
small factor needed by the regular-axis contraction argument.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def axisWeight (x : ℝ) : ℝ := x*(2-x)

theorem weight_ray (x : ℝ) : axisWeight x=ang (1-x) := by unfold axisWeight ang; ring

theorem weight_nonneg {x : ℝ} (h : x∈Icc (0:ℝ) 1) : 0≤axisWeight x :=
  mul_nonneg h.1 (by linarith [h.2])

theorem weight_pos {x : ℝ} (h : x∈Ioc (0:ℝ) 1) : 0<axisWeight x :=
  mul_pos h.1 (by linarith [h.2])

theorem weight_mono {x y : ℝ} (h : x≤y) (hy : y≤1) : axisWeight x≤axisWeight y := by
  unfold axisWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤2-x-y)]

def axisPrimitive (f : ℝ→ℝ) (x : ℝ) : ℝ := (∫ z in (0:ℝ)..x, axisWeight z*f z)/axisWeight x

@[simp] theorem axisPrimitive_zero (f : ℝ→ℝ) : axisPrimitive f 0=0 := by simp [axisPrimitive]

theorem axisPrimitive_bound {f : ℝ→ℝ} {x B : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (H : ∀ z ∈ Icc 0 x, |f z|≤B) : |axisPrimitive f x|≤B*x := by
  rcases eq_or_lt_of_le hx.1 with r|xp
  · subst x; simp
  · have w := weight_pos ⟨xp,hx.2⟩
    have b := (abs_nonneg (f 0)).trans (H 0 ⟨le_rfl,xp.le⟩)
    have E := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x)
      (f:=fun z : ℝ=>axisWeight z*f z) (C:=axisWeight x*B) (by
        intro z hz
        rw [uIoc_of_le xp.le] at hz
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg ⟨hz.1.le,hz.2.trans hx.2⟩)]
        exact mul_le_mul (weight_mono hz.2 hx.2) (H z ⟨hz.1.le,hz.2⟩) (abs_nonneg _) w.le)
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos xp] at E
    unfold axisPrimitive
    rw [abs_div,abs_of_pos w]
    apply (div_le_iff₀ w).mpr
    linarith [show axisWeight x*B*x=(B*x)*axisWeight x by ring]

theorem axisPrimitive_cont {f : ℝ→ℝ} (hf : Continuous f) {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    ContinuousOn (axisPrimitive f) (Icc 0 d) := by
  have wc : Continuous axisWeight := by unfold axisWeight; fun_prop
  have cf : Continuous (fun z=>axisWeight z*f z) := wc.mul hf
  have I := intervalIntegral.continuous_primitive (μ:=volume) (fun a b=>cf.intervalIntegrable a b) 0
  intro x hx
  rcases eq_or_lt_of_le hx.1 with r|xp
  · subst x
    obtain ⟨b,hb,H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr d0) hf.abs.continuousOn
    change Tendsto (axisPrimitive f) _ (𝓝 (axisPrimitive f 0))
    rw [axisPrimitive_zero]
    have L : Tendsto (fun x:ℝ=>|f b| * x) (𝓝[Icc 0 d] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Icc (0:ℝ) d))).const_mul |f b|)
    apply squeeze_zero_norm' _ L
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact axisPrimitive_bound ⟨hx.1,hx.2.trans d1⟩ (fun z hz=>H ⟨hz.1,hz.2.trans hx.2⟩)
  · exact (I.continuousAt.div wc.continuousAt (weight_pos ⟨xp,hx.2.trans d1⟩).ne').continuousWithinAt

theorem axisPrimitive_difference {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    axisPrimitive f x-axisPrimitive g x=axisPrimitive (fun y=>f y-g y) x := by
  have W : Continuous axisWeight := by unfold axisWeight; fun_prop
  have F : Continuous (fun y=>axisWeight y*f y) := W.mul hf
  have G : Continuous (fun y=>axisWeight y*g y) := W.mul hg
  unfold axisPrimitive
  rw [←sub_div,←intervalIntegral.integral_sub (F.intervalIntegrable _ _) (G.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem axisPrimitive_dist {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) {x B : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (H : ∀ z∈Icc 0 x, dist (f z) (g z) ≤ B) :
    dist (axisPrimitive f x) (axisPrimitive g x) ≤ B*x := by
  rw [Real.dist_eq,axisPrimitive_difference hf hg]
  exact axisPrimitive_bound hx H

theorem axisPrimitive_weighted_deriv {f : ℝ→ℝ} (hf : Continuous f) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun y=>axisWeight y*axisPrimitive f y) (axisWeight x*f x) x := by
  have W : Continuous axisWeight := by unfold axisWeight; fun_prop
  have F : Continuous (fun z=>axisWeight z*f z) := W.mul hf
  have D := intervalIntegral.integral_hasDerivAt_right (F.intervalIntegrable 0 x)
    (F.aestronglyMeasurable.stronglyMeasurableAtFilter) F.continuousAt
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  unfold axisPrimitive
  field_simp [(weight_pos ⟨hy.1,hy.2.le⟩).ne']

#print axioms axisPrimitive_cont
#print axioms axisPrimitive_dist
end AdS4CFT3.DiskThermal.BlackBrane
