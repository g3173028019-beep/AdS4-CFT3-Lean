import AdS4CFT3.DiskQESAngularRadialAffinePrimitive
import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The actual closed radial chart and its physical L² source norm
The closed-chart uniform height norm controls the radial
L² height-dependent state force because the physical
radial parameter has actual unit volume.  This is not an
assumed area coercivity estimate.  In particular the
state force may be prescribed as an affine function of
the actual height, with positive quadratic state energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

abbrev RadialChartMeasure := volume.restrict (Ioo (0:ℝ) 1)

local instance : IsFiniteMeasure RadialChartMeasure := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem radial_source_norm_actual_L2 {F : ℝ→ℝ} (H : MemLp F 2 RadialChartMeasure):
    radialAffineSourceNorm F=‖H.toLp F‖ := by
  have A:=actual_L2_inner_real_measure H H
  rw [real_inner_self_eq_norm_sq] at A
  simp only [←sq] at A
  unfold radialAffineSourceNorm
  change sqrt (∫x,F x^2 ∂RadialChartMeasure)=_
  rw [←A,sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem radial_source_norm_triangle {F G : ℝ→ℝ}
    (A : MemLp F 2 RadialChartMeasure) (B : MemLp G 2 RadialChartMeasure):
    radialAffineSourceNorm (F+G)≤radialAffineSourceNorm F+radialAffineSourceNorm G := by
  rw [radial_source_norm_actual_L2 (A.add B),radial_source_norm_actual_L2 A,
    radial_source_norm_actual_L2 B,MemLp.toLp_add]
  exact norm_add_le _ _

theorem actual_bounded_radial_source_memLp {F : ℝ→ℝ} {C : ℝ}
    (M : Measurable F) (B : ∀t,‖F t‖≤C):MemLp F 2 RadialChartMeasure :=
  (memLp_const C).mono' M.aestronglyMeasurable (ae_of_all _ B)

theorem actual_bounded_radial_source_L2 {F : ℝ→ℝ} {C : ℝ} (C0 : 0≤C)
    (M : Measurable F) (B : ∀t,‖F t‖≤C):radialAffineSourceNorm F≤C := by
  have A:=actual_bounded_radial_source_memLp M B
  have I:Integrable (fun x:ℝ=>F x^2) RadialChartMeasure:=by
    have E:(fun x:ℝ=>F x^2)=F*F:=by
      funext x
      change F x^2=F x*F x
      ring
    rw [E]
    exact A.integrable_mul A
  have K:Integrable (fun _:ℝ=>C^2) RadialChartMeasure:=integrable_const _
  have E:(∫x,F x^2 ∂RadialChartMeasure)≤C^2:=by
    have P:∀t:ℝ,F t^2≤C^2:=by
      intro t
      have Q:= (sq_le_sq₀ (norm_nonneg (F t)) C0).mpr (B t)
      simpa only [Real.norm_eq_abs,sq_abs] using Q
    apply (integral_mono I K P).trans_eq
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  unfold radialAffineSourceNorm
  exact (sqrt_le_sqrt E).trans_eq (sqrt_sq C0)

abbrev RadialClosedChart := Icc (0:ℝ) 1
abbrev RadialClosedHeight := C(RadialClosedChart,ℝ)

def radialClosedHeightExtension (v : RadialClosedHeight) (t : ℝ):ℝ :=
  v ⟨infinitePhysicalClamp t,infinite_clamp_mem t⟩

theorem radial_closed_height_extension_eq (v : RadialClosedHeight) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    radialClosedHeightExtension v t=v ⟨t,T⟩ := by
  unfold radialClosedHeightExtension
  congr 1
  apply Subtype.ext
  change max 0 (min 1 t)=t
  rw [min_eq_right T.2,max_eq_right T.1]

theorem radial_closed_height_extension_continuous (v : RadialClosedHeight):
    Continuous (radialClosedHeightExtension v) := by
  have C:Continuous infinitePhysicalClamp:=by unfold infinitePhysicalClamp;fun_prop
  exact v.continuous.comp (C.subtype_mk infinite_clamp_mem)

theorem radial_closed_height_extension_bound (v : RadialClosedHeight) (t : ℝ):
    ‖radialClosedHeightExtension v t‖≤‖v‖:=v.norm_coe_le_norm _

theorem radial_closed_height_extension_add (v w : RadialClosedHeight) (t : ℝ):
    radialClosedHeightExtension (v+w) t=radialClosedHeightExtension v t+radialClosedHeightExtension w t:=rfl

theorem radial_closed_height_extension_sub (v w : RadialClosedHeight) (t : ℝ):
    radialClosedHeightExtension (v-w) t=radialClosedHeightExtension v t-radialClosedHeightExtension w t:=rfl

theorem radial_closed_height_extension_scaled_L2 (v : RadialClosedHeight) (l : ℝ):
    MemLp (fun t=>l*radialClosedHeightExtension v t) 2 RadialChartMeasure := by
  apply actual_bounded_radial_source_memLp (C:=|l| *‖v‖)
    ((continuous_const.mul (radial_closed_height_extension_continuous v)).measurable)
  intro t
  change ‖l*radialClosedHeightExtension v t‖≤|l| * ‖v‖
  rw [norm_mul,Real.norm_eq_abs l]
  exact mul_le_mul_of_nonneg_left (radial_closed_height_extension_bound v t) (abs_nonneg _)

theorem radial_closed_height_extension_scaled_L2_bound (v : RadialClosedHeight) (l : ℝ):
    radialAffineSourceNorm (fun t=>l*radialClosedHeightExtension v t)≤|l| *‖v‖ := by
  apply actual_bounded_radial_source_L2 (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    ((continuous_const.mul (radial_closed_height_extension_continuous v)).measurable)
  intro t
  change ‖l*radialClosedHeightExtension v t‖≤|l| * ‖v‖
  rw [norm_mul,Real.norm_eq_abs l]
  exact mul_le_mul_of_nonneg_left (radial_closed_height_extension_bound v t) (abs_nonneg _)

#print axioms radial_source_norm_actual_L2
#print axioms actual_bounded_radial_source_L2
#print axioms radial_closed_height_extension_scaled_L2_bound
end AdS4CFT3.DiskQES.Angular
