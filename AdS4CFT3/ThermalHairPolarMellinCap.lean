import AdS4CFT3.ThermalHairPolarNormalUniqueness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The indicial inverse without an archived optical background

For Re a>0 the true model inverse of x∂ₓ+a is a Mellin average
∫₀¹ t^(a−1) f(R+t(x−R))dt. It acts on the full closed-slab sup-norm
space, has norm at most 1/Re a and takes f(R) to f(R)/a. In contrast
to the optical representation its phase requires no tortoise function
or horizon limit. This gives an independent constructive center inverse.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex MeasureTheory
open scoped Interval Topology

variable {R b : ℝ}

def ray (rb : R≤b) (f : SlabPath R b) (x t : ℝ) := extendPath rb f (R+(x-R)*t)
def mellinRaw (rb : R≤b) (a : ℂ) (f : SlabPath R b) (x : ℝ) :=
  ∫ t in (0:ℝ)..1,(t:ℂ)^(a-1)*ray rb f x t

theorem ray_cont_t (rb : R≤b) (f : SlabPath R b) (x : ℝ) : Continuous (ray rb f x) :=
  (extend_continuous f).comp (continuous_const.add (continuous_const.mul continuous_id))
theorem ray_cont_x (rb : R≤b) (f : SlabPath R b) (t : ℝ) : Continuous (fun x=>ray rb f x t) :=
  (extend_continuous f).comp (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const))

theorem mellin_integrable (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f : SlabPath R b) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ=>(t:ℂ)^(a-1)*ray rb f x t) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_cpow' (by simp only [sub_re,one_re];linarith : -1<(a-1).re)).mul_continuousOn
    (ray_cont_t rb f x).continuousOn

theorem mellin_majorant (rb : R≤b) (a : ℂ) (f : SlabPath R b) (x : ℝ) {t : ℝ} (pt : 0<t) :
    ‖(t:ℂ)^(a-1)*ray rb f x t‖≤t^(a.re-1)*‖f‖ := by
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos pt,sub_re,one_re]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.rpow_nonneg pt.le _)

theorem mellinRaw_cont (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f : SlabPath R b) : Continuous (mellinRaw rb a f) := by
  have I:IntervalIntegrable (fun t : ℝ=>t^(a.re-1)*‖f‖) volume 0 1:=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<a.re-1)).mul_const _
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun t : ℝ=>t^(a.re-1)*‖f‖)
  · intro x;exact (mellin_integrable rb a pa f x).aestronglyMeasurable
  · intro x;apply Filter.Eventually.of_forall;intro t h
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at h;exact mellin_majorant rb a f x h.1
  · exact I
  · apply Filter.Eventually.of_forall;intro t _;exact continuous_const.mul (ray_cont_x rb f t)

def mellinPath (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f : SlabPath R b) : SlabPath R b :=
  ⟨fun x=>mellinRaw rb a f x,(mellinRaw_cont rb a pa f).comp continuous_subtype_val⟩

theorem mellinPath_bound (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f : SlabPath R b) :
    ‖mellinPath rb a pa f‖≤(a.re)⁻¹*‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr pa.le) (norm_nonneg f))).mpr
  intro x
  have ir:=intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=1) (by linarith : -1<a.re-1)
  have M:=intervalIntegral.norm_integral_le_of_norm_le (a:=0) (b:=1) (μ:=volume) (by norm_num)
    (Filter.Eventually.of_forall (fun (t : ℝ) (h : t∈Ioc (0:ℝ) 1)=>mellin_majorant rb a f x h.1)) (ir.mul_const ‖f‖)
  apply M.trans_eq
  rw [intervalIntegral.integral_mul_const,integral_rpow (Or.inl (by linarith))]
  simp [pa.ne']

theorem mellinPath_tip (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f : SlabPath R b) :
    mellinPath rb a pa f ⟨R,⟨le_rfl,rb⟩⟩=f ⟨R,⟨le_rfl,rb⟩⟩/a := by
  have nz:a≠0:=by intro h;simpa [h] using pa
  have e:R∈Icc R b:=⟨le_rfl,rb⟩
  change (∫ t in (0:ℝ)..1,(t:ℂ)^(a-1)*extendPath rb f (R+(R-R)*t))=_
  simp only [sub_self,zero_mul,add_zero,extend_at f e]
  rw [intervalIntegral.integral_mul_const,integral_cpow (Or.inl (by simp only [sub_re,one_re];linarith))]
  simp [nz,div_eq_mul_inv,mul_comm]

theorem mellinPath_add (rb : R≤b) (a : ℂ) (pa : 0<a.re) (f g : SlabPath R b) :
    mellinPath rb a pa (f+g)=mellinPath rb a pa f+mellinPath rb a pa g := by
  ext x
  have e : (fun t : ℝ=>(t:ℂ)^(a-1)*ray rb (f+g) x t)=fun t : ℝ=>(t:ℂ)^(a-1)*ray rb f x t+(t:ℂ)^(a-1)*ray rb g x t:=by
    funext t;exact mul_add .. 
  change (∫t in (0:ℝ)..1,(t:ℂ)^(a-1)*ray rb (f+g) x t)=mellinRaw rb a f x+mellinRaw rb a g x
  rw [e];exact intervalIntegral.integral_add (mellin_integrable rb a pa f _) (mellin_integrable rb a pa g _)

theorem mellinPath_smul (rb : R≤b) (a : ℂ) (pa : 0<a.re) (c : ℂ) (f : SlabPath R b) :
    mellinPath rb a pa (c • f)=c • mellinPath rb a pa f := by
  ext x
  have e : (fun t : ℝ=>(t:ℂ)^(a-1)*ray rb (c • f) x t)=fun t : ℝ=>c*((t:ℂ)^(a-1)*ray rb f x t):=by
    funext t;change (t:ℂ)^(a-1)*(c*ray rb f x t)=c*((t:ℂ)^(a-1)*ray rb f x t);ring
  change (∫t in (0:ℝ)..1,(t:ℂ)^(a-1)*ray rb (c • f) x t)=c*mellinRaw rb a f x
  rw [e,intervalIntegral.integral_const_mul];rfl

def mellinInverse (rb : R≤b) (a : ℂ) (pa : 0<a.re) : Op (SlabPath R b) :=
  (show SlabPath R b→ₗ[ℂ]SlabPath R b from
    ⟨⟨mellinPath rb a pa,mellinPath_add rb a pa⟩,mellinPath_smul rb a pa⟩).mkContinuous (a.re)⁻¹ (mellinPath_bound rb a pa)

theorem mellinInverse_norm (rb : R≤b) (a : ℂ) (pa : 0<a.re) : ‖mellinInverse rb a pa‖≤(a.re)⁻¹ :=
  (mellinInverse rb a pa).opNorm_le_bound (inv_nonneg.mpr pa.le) (mellinPath_bound rb a pa)

#print axioms mellinInverse_norm
#print axioms mellinPath_tip
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
