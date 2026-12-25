import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real

/-!
# The off-center ball kernel determines each full radial pushforward

For a finite nonnegative spatial measure and a nonnegative squared
distance β, the dimensionless ball observable is ∫(s−β)_+ dμ at
s=R². Its right derivative is the measure of {β≤s}, *including a
possible shell atom*. No density, differentiability, compact support
or interchange of a distributional second derivative is required.
General signed finite differences are handled by comparing two
positive measures.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.BulkBallTomography

def hinge (s u : ℝ) := max (s-u) 0
def increment (s h u : ℝ) := (hinge (s+h) u-hinge s u)/h
def observable {X : Type*} [MeasurableSpace X] (μ : Measure X) (β : X→ℝ) (s : ℝ) := ∫x,hinge s (β x) ∂μ

theorem increment_one {h s u : ℝ} (hp : 0<h) (U : u≤s) : increment s h u=1 := by
  unfold increment hinge; rw [max_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp [hp.ne']; ring

theorem increment_zero {h s u : ℝ} (hp : 0<h) (U : s+h≤u) : increment s h u=0 := by
  unfold increment hinge; rw [max_eq_right (by linarith),max_eq_right (by linarith)]; simp

theorem increment_range {h : ℝ} (hp : 0<h) (s u : ℝ) : 0 ≤ increment s h u ∧ increment s h u≤1 := by
  by_cases U : u≤s
  · rw [increment_one hp U]; norm_num
  by_cases W : s+h≤u
  · rw [increment_zero hp W]; norm_num
  unfold increment hinge; rw [max_eq_left (by linarith),max_eq_right (by linarith),sub_zero]
  constructor
  · exact div_nonneg (by linarith) hp.le
  · apply (div_le_iff₀ hp).mpr; linarith

theorem shell_step (s u : ℝ) :
    Tendsto (fun h=>increment s h u) (𝓝[>] (0:ℝ)) (𝓝 (if u≤s then (1:ℝ) else 0)) := by
  by_cases U : u≤s
  · rw [if_pos U]; apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h H; exact (increment_one H U).symm
  · rw [if_neg U]; apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show 0<u-s by linarith)] with h H
    exact (increment_zero H.1 (by linarith only [H.2])).symm

theorem hinge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {β : X→ℝ} (M : Measurable β) (N : ∀x,0≤β x) (s : ℝ) : Integrable (fun x=>hinge s (β x)) μ := by
  apply (integrable_const (max s 0)).mono' (Measurable.aestronglyMeasurable (by unfold hinge; fun_prop))
  apply ae_of_all; intro x; rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le_max_right _ (sub_le_self _ (N x))

theorem shell_distribution {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {β : X→ℝ} (M : Measurable β) (N : ∀x,0≤β x) (s : ℝ) :
    Tendsto (fun h:ℝ=>(observable μ β (s+h)-observable μ β s)/h) (𝓝[>] (0:ℝ))
      (𝓝 (μ.real (β ⁻¹' Iic s))) := by
  let A:=β ⁻¹' Iic s
  have K : Tendsto (fun h:ℝ=>∫x,increment s h (β x) ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫x,A.indicator (fun _ : X=>(1:ℝ)) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
    · apply Eventually.of_forall; intro h; apply Measurable.aestronglyMeasurable; unfold increment hinge; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with h H; apply ae_of_all; intro x
      obtain ⟨P,B⟩:=increment_range (show 0<h from H) s (β x)
      rw [Real.norm_eq_abs,abs_of_nonneg P]; exact B
    · exact integrable_const 1
    · apply ae_of_all; intro x; simpa [A,Set.indicator] using shell_step s (β x)
  rw [integral_indicator_const] at K
  · simp only [smul_eq_mul,mul_one] at K
    apply K.congr; intro h; unfold observable increment
    rw [integral_div,integral_sub (hinge_integrable M N _) (hinge_integrable M N s)]
  · exact M measurableSet_Iic

theorem pushforward_determined {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {β : X→ℝ} (M : Measurable β) (N : ∀x,0≤β x)
    (same : ∀s:ℝ,observable μ β s=observable ν β s) : Measure.map β μ=Measure.map β ν := by
  apply Measure.ext_of_Iic; intro s
  rw [Measure.map_apply M measurableSet_Iic,Measure.map_apply M measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  have H:=shell_distribution (μ:=μ) M N s
  have J:=shell_distribution (μ:=ν) M N s
  simp only [same] at H
  exact tendsto_nhds_unique H J

theorem nonpositive_radius {X : Type*} [MeasurableSpace X] (μ : Measure X) {β : X→ℝ} (N : ∀x,0≤β x)
    {s : ℝ} (S : s≤0) : observable μ β s=0 := by
  have E : (fun x=>hinge s (β x))=fun _=>0 := by
    funext x; unfold hinge; apply max_eq_right; linarith only [S,N x]
  unfold observable; rw [E]; simp

#print axioms shell_distribution
#print axioms pushforward_determined
end AdS4CFT3.BulkBallTomography
