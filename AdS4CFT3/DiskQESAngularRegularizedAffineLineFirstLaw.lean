import AdS4CFT3.DiskQESAngularRegularizedStateEntropyEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Unconditional exact first law for the genuinely regularized affine-state minimum
At any given positive regularization λ and any affine
measured state force, the actual unique physical
regularized minimizer already exists. Along any
independent force line F+sG, the true minimized
unnormalized entropy is differentiable, with
derivative at s=0 equal to ε⟨G,H u_λ(F)⟩.
This follows from the exact finite quadratic
envelope remainder, not a differentiated optimizing
surface or assumption of unregularized QES
existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualRegularizedStateSolution {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l):
    periodicPhysicalClosure H P :=
  Classical.choose (ExistsUnique.exists (actual_regularized_physical_primal_exists_unique H P F eps L))

theorem actual_regularized_state_solution_minimum {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (v : periodicPhysicalClosure H P):
    regularizedPhysicalAffinePrimal H P F eps l (actualRegularizedStateSolution H P F eps L)≤
      regularizedPhysicalAffinePrimal H P F eps l v:=
  Classical.choose_spec (ExistsUnique.exists (actual_regularized_physical_primal_exists_unique H P F eps L)) v

def actualRegularizedAffineLineValue {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l) (s : ℝ):ℝ:=
  regularizedPhysicalAffinePrimal H P (physicalAffineStateLine F G s) eps l
    (actualRegularizedStateSolution H P (physicalAffineStateLine F G s) eps L)

theorem actual_regularized_affine_line_value_remainder {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2)
    {eps l : ℝ} (E : 0<eps) (L : 0<l) (s : ℝ):
    |actualRegularizedAffineLineValue H P F G eps L s-actualRegularizedAffineLineValue H P F G eps L 0-
      s*(eps*inner ℝ G (periodicHeightOperator H P (actualRegularizedStateSolution H P F eps L)))|≤
      (eps^2*‖G‖^2/(2*l))*s^2 := by
  let u:=actualRegularizedStateSolution H P F eps L
  let v:=actualRegularizedStateSolution H P (physicalAffineStateLine F G s) eps L
  have A:=actual_regularized_affine_envelope_remainder H P F (physicalAffineStateLine F G s) E L u v
    (actual_regularized_state_solution_minimum H P F eps L)
    (actual_regularized_state_solution_minimum H P (physicalAffineStateLine F G s) eps L)
  have B:physicalAffineStateLine F G s-F=s • G:=by unfold physicalAffineStateLine;module
  unfold actualRegularizedAffineEnvelopeDefect at A
  rw [B,real_inner_smul_left G (periodicHeightOperator H P u) s,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at A
  unfold actualRegularizedAffineLineValue
  have C:physicalAffineStateLine F G 0=F:=by unfold physicalAffineStateLine;rw [zero_smul,add_zero]
  rw [C]
  change |regularizedPhysicalAffinePrimal H P (physicalAffineStateLine F G s) eps l v-
    regularizedPhysicalAffinePrimal H P F eps l u-s*(eps*inner ℝ G (periodicHeightOperator H P u))|≤_
  rw [show s*(eps*inner ℝ G (periodicHeightOperator H P u))=eps*(s*inner ℝ G (periodicHeightOperator H P u)) by ring]
  exact A.trans_eq (by ring)

theorem actual_regularized_affine_line_hasDerivAt {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2)
    {eps l : ℝ} (E : 0<eps) (L : 0<l):
    HasDerivAt (actualRegularizedAffineLineValue H P F G eps L)
      (eps*inner ℝ G (periodicHeightOperator H P (actualRegularizedStateSolution H P F eps L))) 0 := by
  let f:=actualRegularizedAffineLineValue H P F G eps L
  let d:=eps*inner ℝ G (periodicHeightOperator H P (actualRegularizedStateSolution H P F eps L))
  let K:ℝ:=eps^2*‖G‖^2/(2*l)
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  simp only [zero_add]
  have A:Tendsto (fun s:ℝ=>K*|s|) (𝓝[≠] 0) (𝓝 (0:ℝ)):=by
    have B:Tendsto (fun s:ℝ=>|s|) (𝓝[≠] 0) (𝓝 0):=by
      simpa only [abs_zero] using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using B.const_mul K
  apply squeeze_zero' (Eventually.of_forall fun s=>norm_nonneg _) _ A
  filter_upwards [self_mem_nhdsWithin] with s X
  have N:s≠0:=X
  have B:=actual_regularized_affine_line_value_remainder H P F G E L s
  change ‖s⁻¹ • (f s-f 0)-d‖≤K*|s|
  rw [smul_eq_mul,show s⁻¹*(f s-f 0)-d=(f s-f 0-s*d)/s by field_simp [N] <;> ring,Real.norm_eq_abs,abs_div]
  have D:|f s-f 0-s*d|≤K*s^2:=B
  exact (div_le_div_of_nonneg_right D (abs_nonneg s)).trans_eq (by
    rw [←sq_abs s]
    field_simp [(abs_pos.mpr N).ne'] <;> ring)

#print axioms actual_regularized_affine_line_hasDerivAt
end AdS4CFT3.DiskQES.Angular
