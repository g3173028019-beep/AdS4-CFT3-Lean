import AdS4CFT3.HydroSpectralGlobalRNBareNoise
import AdS4CFT3.HydroSpectralGlobalRNTimeSignal
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Removing the short-time RN cusp leaves a twice differentiable signal

The normalized unit-width Cauchy line is used only as an invertible
reference for the continuum level. Its high-frequency tail agrees with
the universal stress/current coefficient. The remaining signed density
has two absolutely integrable frequency moments. This yields ordinary
differentiation of its time transform, including exactly at zero time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def shortSpectrum {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :=
  staticSpectrum ha ν u v q ω-line (uvMatrix a (q^2) ν u v) 1 ω

theorem short_spectral_identity {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :
    ω^2*shortSpectrum ha ν u v q ω=
      absorptionRemainder ha ν u v q ω+line (uvMatrix a (q^2) ν u v) 1 ω := by
  rw [renormalized_density]; unfold shortSpectrum line
  have d:(1:ℝ)^2+ω^2≠0 := by positivity
  field_simp [d]; ring

theorem weighted_middle {D : ℝ → ℝ} (I : Integrable D) (J : Integrable (fun ω:ℝ=>ω^2*D ω)) :
    Integrable (fun ω:ℝ=>ω*D ω) := by
  apply (I.norm.add J.norm).mono' (continuous_id.aestronglyMeasurable.mul I.aestronglyMeasurable)
  apply ae_of_all; intro ω; dsimp only [Pi.add_apply]
  change ‖ω * D ω‖ ≤ ‖D ω‖ + ‖ω^2 * D ω‖
  rw [norm_mul,norm_mul,Real.norm_eq_abs ω,Real.norm_of_nonneg (sq_nonneg _)]
  have h:|ω|≤1+ω^2 := by nlinarith only [sq_nonneg (|ω|-1),sq_abs ω,abs_nonneg ω]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg (D ω))).trans_eq (by ring)

theorem short_moments {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) :
    let D:=shortSpectrum ha ν u v q
    let U:=uvMatrix a (q^2) ν u v; let V:=secondMatrix a (q^2) ν u v
    Integrable D ∧ Integrable (fun ω:ℝ=>ω*D ω) ∧ Integrable (fun ω:ℝ=>ω^2*D ω) ∧
      (∫ω:ℝ,ω^2*D ω)=Real.pi*(V+U) := by
  dsimp only
  let D:=shortSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  have l:=line_integrable U (by norm_num : (0:ℝ)<1)
  have i:Integrable D := ((physical_dispersion ap ha qn vn u v).1).sub l
  obtain ⟨I,E⟩:=first_absorption_sum ap ha qn vn u v
  have id:(fun ω:ℝ=>ω^2*D ω)=fun ω:ℝ=>absorptionRemainder ha ν u v q ω+line U 1 ω :=
    funext (short_spectral_identity ha ν u v q)
  have j:Integrable (fun ω:ℝ=>ω^2*D ω) := id ▸ I.add l
  refine ⟨i,weighted_middle i j,j,?_⟩
  change (∫ω:ℝ,ω^2*D ω)=_
  rw [id,integral_add I l,E,line_mass U (by norm_num)]; unfold U; ring

def sineSlope (D : ℝ → ℝ) (t : ℝ) := ∫ω:ℝ,-Real.sin (t*ω)*(ω*D ω)
def cosineCurvature (D : ℝ → ℝ) (t : ℝ) := ∫ω:ℝ,-Real.cos (t*ω)*(ω^2*D ω)

theorem sine_integrable {F : ℝ → ℝ} (I : Integrable F) (t : ℝ) :
    Integrable (fun ω:ℝ=> -Real.sin (t*ω)*F ω) := by
  apply I.bdd_mul (c:=1)
  · exact (show Continuous (fun ω:ℝ=> -Real.sin (t*ω)) by fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun ω=>by rw [norm_neg]; exact Real.abs_sin_le_one _)

theorem cosine_differentiation {D : ℝ → ℝ} (I : Integrable D) (J : Integrable (fun ω:ℝ=>ω*D ω))
    (t : ℝ) : HasDerivAt (cosineProbe D) (sineSlope D t) t := by
  let F:=fun t ω:ℝ=>Real.cos (t*ω)*D ω
  let G:=fun t ω:ℝ=>-Real.sin (t*ω)*(ω*D ω)
  have r:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (μ:=volume)
    (bound:=fun ω:ℝ=>‖ω*D ω‖) (s:=univ) (x₀:=t) univ_mem
    (Eventually.of_forall fun y=>(cosine_integrable I y).aestronglyMeasurable) (cosine_integrable I t)
    (sine_integrable J t).aestronglyMeasurable (by
      apply ae_of_all; intro ω y _; unfold G; rw [norm_mul,norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)) J.norm (by
      apply ae_of_all; intro ω y _
      apply ((((hasDerivAt_id' y).mul_const ω).cos).mul_const (D ω)).congr_deriv
      unfold G; ring)
  exact r.2

theorem sine_differentiation {D : ℝ → ℝ} (I : Integrable (fun ω:ℝ=>ω*D ω))
    (J : Integrable (fun ω:ℝ=>ω^2*D ω)) (t : ℝ) :
    HasDerivAt (sineSlope D) (cosineCurvature D t) t := by
  let F:=fun t ω:ℝ=>-Real.sin (t*ω)*(ω*D ω)
  let G:=fun t ω:ℝ=>-Real.cos (t*ω)*(ω^2*D ω)
  have k : Integrable (G t) := by
    apply J.bdd_mul (c:=1) (f:=fun ω:ℝ=> -Real.cos (t*ω))
    · exact (show Continuous (fun ω:ℝ=> -Real.cos (t*ω)) by fun_prop).aestronglyMeasurable
    · exact ae_of_all _ (fun ω=>by rw [norm_neg]; exact Real.abs_cos_le_one _)
  have r:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (μ:=volume)
    (bound:=fun ω:ℝ=>‖ω^2*D ω‖) (s:=univ) (x₀:=t) univ_mem
    (Eventually.of_forall fun y=>(sine_integrable I y).aestronglyMeasurable) (sine_integrable I t)
    k.aestronglyMeasurable (by
      apply ae_of_all; intro ω y _; unfold G; rw [norm_mul,norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) J.norm (by
      apply ae_of_all; intro ω y _
      apply (((((hasDerivAt_id' y).mul_const ω).sin).neg).mul_const (ω*D ω)).congr_deriv
      unfold G; ring)
  exact r.2

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
