import AdS4CFT3.DiskQESAngularMeasuredModeMomentL2
import AdS4CFT3.DiskQESAngularFiniteModeRimHardySharp

/-!
# Uniform actual graph moment UV bound by the genuine physical energy
Each true physical graph has actual zero rim height. Apply
the sharp radial Hardy estimate on almost every angular
ray, integrate its true radial energy over the circle,
and apply the actual real cosine Cauchy-Schwarz bound.
The resulting true moment satisfies
|f_q(t)|²≤(8π/9)‖graph gradient‖² t³,
uniformly in frequency and phase. The estimate also holds
for q=0, whose conformal-rim anchoring cannot be inferred
from a nonzero angular mass term.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_graph_height_moment_rim_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (q : ℕ) (β : ℝ)
    {t : ℝ} (T : 0<t) (T1 : t≤1/2):
    (weakPointwiseCosMoment (measuredGraphHeight h) q β t)^2≤(2*π)*‖diskEnergyVector H‖^2*(4/9)*t^3 := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=fullCircleVolume
  let R:=fun x:ℝ×ℝ=>radialWeight x.1*(measuredGraphR h x)^2
  have IR:Integrable R (μ.prod ν):=physical_radial_energy_integrable H
  let E:=fun φ=>∫x,radialWeight x*(graphRadial h x φ)^2 ∂μ
  have IE:Integrable E ν:=IR.integral_prod_right
  have U:t∈Ioo (0:ℝ) 1:=⟨T,T1.trans_lt (by norm_num)⟩
  have C:Continuous (h t):=continuous_iff_continuousAt.mpr fun φ=>(H.jets.q0 t U φ).continuousAt
  have CH:MemLp (h t) 2 ν:=by
    obtain ⟨D,D0,V⟩:=H.uvCubic
    apply MemLp.of_bound C.aestronglyMeasurable (D*t^3)
    exact ae_of_all _ fun φ=>by rw [Real.norm_eq_abs];exact V t (Ioo_subset_Icc_self U) φ
  let c:=fun φ:ℝ=>cos ((q:ℝ)*φ+β)
  have CC:Continuous c:=by unfold c;fun_prop
  have CL:MemLp c 2 ν:=by
    apply MemLp.of_bound CC.aestronglyMeasurable 1
    exact ae_of_all _ fun φ=>by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have CN:(∫φ,c φ^2 ∂ν)≤2*π:=by
    calc
      _≤∫φ,(1:ℝ) ∂ν:=integral_mono CL.integrable_sq (integrable_const _) fun φ=>by
        unfold c
        nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*φ+β),sq_nonneg (sin ((q:ℝ)*φ+β))]
      _=2*π:=by rw [integral_const,smul_eq_mul,mul_one,show ν.real univ=2*π from full_circle_real_mass]
  have B:(∫φ,(h t φ)^2 ∂ν)≤∫φ,E φ*(4/9)*t^3 ∂ν:=by
    apply integral_mono_ae CH.integrable_sq ((IE.mul_const (4/9)).mul_const (t^3))
    filter_upwards [IR.prod_left_ae] with φ X
    exact finite_radial_mode_actual_sharp_rim_height (u:=fun x=>h x φ)
      (fun x Y=>⟨H.jets.p0 x Y φ,H.jets.pt x Y φ⟩) (physical_graph_rim_height_zero H φ) X T T1
  rw [integral_mul_const,integral_mul_const] at B
  have E0:(∫φ,E φ ∂ν)=∫x,R x ∂diskMeasure:= (integral_prod_symm _ IR).symm
  rw [E0] at B
  have R0:(∫x,R x ∂diskMeasure)≤‖diskEnergyVector H‖^2:=by
    rw [disk_energy_norm_exact]
    unfold R graphQuadValue
    rw [←integral_const_mul]
    apply integral_mono_ae (physical_radial_energy_integrable H) (H.finiteQuad.const_mul 2)
    filter_upwards [ae_actual_depth] with x X
    have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (AnnularRT.ang_pos X))).le
    unfold fullQuad quadratic
    nlinarith only [mul_nonneg W (sq_nonneg (measuredGraphA h x))]
  have A: (weakPointwiseCosMoment (measuredGraphHeight h) q β t)^2≤
      (∫φ,(h t φ)^2 ∂ν)*(2*π):=
    (integral_real_cauchy_sq CH CL).trans (mul_le_mul_of_nonneg_left CN (integral_nonneg fun _=>sq_nonneg _))
  have D:=mul_le_mul_of_nonneg_right B (by positivity : 0≤2*π)
  have K:=mul_le_mul_of_nonneg_right R0 (by positivity : 0≤(4/9:ℝ)*t^3*(2*π))
  nlinarith only [A,D,K]

#print axioms actual_graph_height_moment_rim_bound
end AdS4CFT3.DiskQES.Angular
