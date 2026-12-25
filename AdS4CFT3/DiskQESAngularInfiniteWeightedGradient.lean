import AdS4CFT3.DiskQESAngularInfiniteLeadingEntropy
import AdS4CFT3.DiskQESAngularUniformPhysicalModeEnergy

/-!
# Uniform physical gradients for a smooth infinite Fourier source

Common source gaps at both physical endpoints imply the
actual individual weighted energy bound C_i²·E, with a
common explicit E. Summable amplitudes C_i then bound both
weighted gradient components of the actual infinite graph
and all partial graphs. The square-root energy norm is
summed before squaring, retaining all genuine interference
terms. This supplies a uniform actual quartic dominance.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

structure CommonSupportFourierData (n : ℕ→ℕ) (j : ℕ→ℝ→ℝ) (a b c C : ℝ) (M : ℕ→ℝ) : Prop where
  smooth : SummableInteriorFourierData n j a C M
  rim_positive : 0<b
  middle : b≤c
  axis_interior : c<1
  rim_inner : b<a
  axis_gap : ∀i,∀t∈Icc c 1,j i t=0

theorem weighted_component_norm_bound {w E M x : ℝ} (W : 0<w) (E0 : 0≤E) (M0 : 0≤M)
    (H : w*x^2≤M^2*E):‖x‖≤M*sqrt (E/w) := by
  rw [Real.norm_eq_abs]
  have P:0≤E/w:=div_nonneg E0 W.le
  have D:|x|^2≤(M*sqrt (E/w))^2:=by
    rw [sq_abs,mul_pow,sq_sqrt P]
    rw [←mul_div_assoc]
    exact (le_div_iff₀ W).mpr (by simpa only [mul_comm] using H)
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp D

theorem weighted_component_tsum_bound {w E : ℝ} (W : 0<w) (E0 : 0≤E) {M f : ℕ→ℝ}
    (M0 : ∀i,0≤M i) (MS : Summable M) (H : ∀i,w*(f i)^2≤(M i)^2*E):
    w*(∑'i,f i)^2≤(∑'i,M i)^2*E := by
  have P:0≤E/w:=div_nonneg E0 W.le
  have C:∀i,‖f i‖≤M i*sqrt (E/w):=fun i=>weighted_component_norm_bound W E0 (M0 i) (H i)
  have S:Summable (fun i=>‖f i‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) C (MS.mul_right _)
  have A:‖∑'i,f i‖≤(∑'i,M i)*sqrt (E/w):=
    (norm_tsum_le_tsum_norm S).trans ((S.tsum_le_tsum C (MS.mul_right _)).trans_eq (tsum_mul_right))
  have B0:0≤∑'i,M i:=tsum_nonneg M0
  have D:|∑'i,f i|^2≤((∑'i,M i)*sqrt (E/w))^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by simpa only [Real.norm_eq_abs] using A)
  rw [sq_abs,mul_pow,sq_sqrt P] at D
  exact (mul_le_mul_of_nonneg_left D W.le).trans_eq (by field_simp [W.ne'] <;> ring)

theorem weighted_component_partial_bound {w E : ℝ} (W : 0<w) (E0 : 0≤E) {M f : ℕ→ℝ}
    (M0 : ∀i,0≤M i) (MS : Summable M) (H : ∀i,w*(f i)^2≤(M i)^2*E) (N : ℕ):
    w*(∑i∈Finset.range N,f i)^2≤(∑'i,M i)^2*E := by
  have P:0≤E/w:=div_nonneg E0 W.le
  have C:∀i,‖f i‖≤M i*sqrt (E/w):=fun i=>weighted_component_norm_bound W E0 (M0 i) (H i)
  have A:‖∑i∈Finset.range N,f i‖≤(∑'i,M i)*sqrt (E/w):=by
    apply (norm_sum_le _ _).trans
    rw [←tsum_mul_right]
    exact (Finset.sum_le_sum fun i _=>C i).trans ((MS.mul_right _).sum_le_tsum _
      (fun i _=>mul_nonneg (M0 i) (sqrt_nonneg _)))
  have B0:0≤∑'i,M i:=tsum_nonneg M0
  have D:|∑i∈Finset.range N,f i|^2≤((∑'i,M i)*sqrt (E/w))^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
    (by simpa only [Real.norm_eq_abs] using A)
  rw [sq_abs,mul_pow,sq_sqrt P] at D
  exact (mul_le_mul_of_nonneg_left D W.le).trans_eq (by field_simp [W.ne'] <;> ring)

theorem actual_mode_weighted_gradient_components {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (i : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    let u:=positiveLeadingResponse (n i) (j i)
    let E:=uniformPhysicalModeEnvelope a b c
    radialWeight t*(realModeR (n i) (α i) u t φ)^2≤(M i)^2*E ∧
      angularWeight t*(realModeA (n i) (α i) u t φ)^2≤(M i)^2*E := by
  dsimp only
  let u:=positiveLeadingResponse (n i) (j i)
  let E:=uniformPhysicalModeEnvelope a b c
  have D:=actual_mode_complete_uniform_physical_energy (H.smooth.uniform.positive i) (H.smooth.uniform.source i)
    H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior H.rim_inner (H.smooth.amplitude_nonneg i)
    (H.smooth.amplitude_bound i) (H.smooth.uniform.rim_gap i) (H.axis_gap i) T
  have Q:fullQuad (phaseModeR (n i) (α i) u) (phaseModeA (n i) (α i) u) (t,φ)≤(M i)^2*E/2:=
    (phase_mode_quad_bound (n i) (α i) u (x:=(t,φ)) T).2.trans (div_le_div_of_nonneg_right D (by norm_num))
  change (radialWeight t*(realModeR (n i) (α i) u t φ)^2+angularWeight t*(realModeA (n i) (α i) u t φ)^2)/2≤_ at Q
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  exact ⟨by linarith only [Q,mul_nonneg W (sq_nonneg (realModeA (n i) (α i) u t φ))],
    by linarith only [Q,mul_nonneg P (sq_nonneg (realModeR (n i) (α i) u t φ))]⟩

def infinitePhysicalEnergySup (a b c : ℝ) (M : ℕ→ℝ) := (∑'i,M i)^2*uniformPhysicalModeEnvelope a b c

theorem actual_infinite_quad_uniform_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) x≤
      infinitePhysicalEnergySup a b c M := by
  let E:=uniformPhysicalModeEnvelope a b c
  have E0:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have R:=weighted_component_tsum_bound P E0 H.smooth.amplitude_nonneg H.smooth.amplitude_summable
    (fun i=>(actual_mode_weighted_gradient_components H α i X x.2).1)
  have A:=weighted_component_tsum_bound W E0 H.smooth.amplitude_nonneg H.smooth.amplitude_summable
    (fun i=>(actual_mode_weighted_gradient_components H α i X x.2).2)
  unfold fullQuad measuredGraphR measuredGraphA
  rw [infinite_closed_radial_eq n α j X x.2,infinite_closed_angular_eq n α j X x.2,
    infinite_radial_graph_eq H.smooth α X x.2,infinite_angular_graph_eq H.smooth α X x.2]
  unfold quadratic infiniteModeR infiniteModeA infinitePhysicalEnergySup
  linarith only [R,A]

theorem actual_infinite_partial_quad_uniform_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (N : ℕ) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR (physicalFourierPartial n α j N)) (measuredGraphA (physicalFourierPartial n α j N)) x≤
      infinitePhysicalEnergySup a b c M := by
  have E0:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have R:=weighted_component_partial_bound P E0 H.smooth.amplitude_nonneg H.smooth.amplitude_summable
    (fun i=>(actual_mode_weighted_gradient_components H α i X x.2).1) N
  have A:=weighted_component_partial_bound W E0 H.smooth.amplitude_nonneg H.smooth.amplitude_summable
    (fun i=>(actual_mode_weighted_gradient_components H α i X x.2).2) N
  have U:∀i∈Finset.range N,radialC2 (positiveLeadingResponse (n i) (j i)):=fun i _=>
    (actual_positive_leading_mode (H.smooth.uniform.positive i) (H.smooth.uniform.source i)).physical.equation.jets
  unfold fullQuad measuredGraphR measuredGraphA physicalFourierPartial
  rw [phase_finite_graph_radial _ n α _ U X x.2,phase_finite_graph_angular]
  unfold quadratic infinitePhysicalEnergySup phaseModeR phaseModeA
  unfold realModeR at R
  unfold realModeA at A
  linarith only [R,A]

#print axioms actual_infinite_quad_uniform_bound
#print axioms actual_infinite_partial_quad_uniform_bound
end AdS4CFT3.DiskQES.Angular
