import AdS4CFT3.DiskQESCovariantPoissonKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unit mass, first moment and positivity of the physical null-cut extension

The exact first cosine moment is the latitude √(1−t²), rather than the
ordinary Poisson radius. Consequently the positive measure of angle
separations measured with 1−cos θ is quadratic in physical depth.
This is the local estimate needed to remove the true z-regulator for
smooth boundary shapes, beyond any small Fourier-amplitude argument.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

theorem chart_end {q : ℝ} (P : 0<q) : Tendsto (chart q) atTop (𝓝 π) := by
  have J : Tendsto (fun x:ℝ=>q*x) atTop atTop := (tendsto_const_mul_atTop_of_pos P).mpr tendsto_id
  have T:=((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp J).const_mul (2:ℝ)
  change Tendsto (fun x:ℝ=>2*arctan (q*x)) atTop (𝓝 π)
  simpa only [Function.comp_apply,show 2*(π/2)=π by ring] using T

theorem endpoint_fraction : Tendsto (fun x:ℝ=>x/(1+x^2)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X; positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    rw [←one_div,div_le_div_iff₀ (by positivity) X]; nlinarith

theorem prim_end (q A B : ℝ) : Tendsto (primitive q A B) atTop (𝓝 (π*(A+B*latitude q))) := by
  have J:=(tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).const_mul (A+B*latitude q)
  have S:=(J.add (endpoint_fraction.const_mul (A*latitude q+B))).const_mul (2:ℝ)
  rw [mul_zero,add_zero,show 2*((A+B*latitude q)*(π/2))=π*(A+B*latitude q) by ring] at S
  change Tendsto (fun x:ℝ=>2*((A+B*latitude q)*arctan x+(A*latitude q+B)*x/(1+x^2))) atTop _
  simpa only [mul_div_assoc] using S

theorem half_moments {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (A B : ℝ) :
    (∫θ in (0:ℝ)..π,projected q A B θ)=π*(A+B*latitude q) := by
  have C:=intervalIntegral.continuous_primitive (μ:=volume) (continuous_projected Q A B).intervalIntegrable (0:ℝ)
  have J:=C.continuousAt.tendsto.comp (chart_end Q.1)
  apply tendsto_nhds_unique (J.congr (fun x=>finite_projection Q A B x)) (prim_end q A B)

theorem full_moments {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (A B : ℝ) :
    (∫θ in -π..π,projected q A B θ)=2*π*(A+B*latitude q) := by
  have C:=continuous_projected Q A B
  have E:=intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=π) (f:=projected q A B)
  simp only [neg_zero,projected,K,cos_neg] at E
  rw [←intervalIntegral.integral_add_adjacent_intervals (a:= -π) (b:=0) (c:=π)
    (C.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
  change (∫θ in -π..0,projected q A B θ)+(∫θ in (0:ℝ)..π,projected q A B θ)=_
  rw [show (∫θ in -π..0,projected q A B θ)=(∫θ in (0:ℝ)..π,projected q A B θ) from E.symm,half_moments Q]
  ring

theorem probability {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) :
    (∫θ in -π..π,K q θ)=2*π ∧ (∫θ in -π..π,K q θ*(1-cos θ))=2*π*(1-latitude q) := by
  exact ⟨by simpa [projected] using full_moments Q 1 0,
         by simpa [projected,sub_eq_add_neg] using full_moments Q 1 (-1)⟩

def extend (q : ℝ) (b : ℝ→ℝ) (φ : ℝ) := (∫θ in -π..π,K q θ*b (φ+θ))/(2*π)

theorem kernel_cont {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) : Continuous (K q) := by
  convert continuous_projected Q 1 0 using 1
  funext θ; simp [projected]

theorem bounded_extension {q m M : ℝ} (Q : q∈Ioc (0:ℝ) 1) {b : ℝ→ℝ} (C : Continuous b)
    (B : ∀φ,m≤b φ ∧ b φ≤M) (φ : ℝ) : m≤extend q b φ ∧ extend q b φ≤M := by
  have p : -π≤π := by linarith only [pi_pos]
  have V : 0<2*π := by positivity
  have T : Continuous (fun θ=>K q θ*b (φ+θ)) := (kernel_cont Q).mul (C.comp (continuous_const.add continuous_id))
  have mass:= (probability Q).1
  unfold extend; rw [le_div_iff₀ V,div_le_iff₀ V]
  constructor
  · calc m*(2*π) = ∫θ in -π..π,K q θ*m := by rw [intervalIntegral.integral_mul_const,mass]; ring
         _ ≤ _ := intervalIntegral.integral_mono_on p (((kernel_cont Q).mul continuous_const).intervalIntegrable _ _)
           (T.intervalIntegrable _ _) (fun θ _=>mul_le_mul_of_nonneg_left (B _).1 (kernel_pos Q θ).le)
  · calc _ ≤ ∫θ in -π..π,K q θ*M := intervalIntegral.integral_mono_on p
           (T.intervalIntegrable _ _) (((kernel_cont Q).mul continuous_const).intervalIntegrable _ _)
           (fun θ _=>mul_le_mul_of_nonneg_left (B _).2 (kernel_pos Q θ).le)
         _ = M*(2*π) := by rw [intervalIntegral.integral_mul_const,mass]; ring

#print axioms probability
#print axioms bounded_extension
end AdS4CFT3.DiskQES.ConeKernel
