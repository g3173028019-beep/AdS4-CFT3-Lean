import AdS4CFT3.DiskQESAngularCubicModeMoments
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds

/-!
# Actual physical source-mode dual energy and full work integrability
The cubic physical current is κ times the true linear
current. The actual source weighted-gradient components
κ√p h_t and κ√w h_φ are already L² for the physical
bounded leading Jacobi density. Their measured scalar
angular moments are therefore L² on the full depth
interval. In terms of the actual radial and angular
source current moments A,B, these moments are A/√p,
B/√w. Thus real strong finite-energy corrected modes
have genuinely integrable full radial and angular source
work, including both singular endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem cubic_radial_source_moment_normalized_eq {h : ℝ→ℝ→ℝ}
    (q : ℕ) (β t : ℝ) (T : t∈Ioo (0:ℝ) 1):
    cubicSourceRadialCosMoment h q β t/sqrt (radialWeight t)=
      weakPointwiseCosMoment (fun x=>cubicWeakMultiplier h x*physicalWeightedR h x) q β t := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold cubicSourceRadialCosMoment weakPointwiseCosMoment
  rw [←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun φ=>by
    change physicalCubicRadialCurrent h t φ*cos ((q:ℝ)*φ+β)/sqrt (radialWeight t)=
      cubicWeakMultiplier h (t,φ)*physicalWeightedR h (t,φ)*cos ((q:ℝ)*φ+β)
    unfold physicalCubicRadialCurrent linearRadial physicalWeightedR measuredGraphR
    field_simp [(sqrt_pos.mpr P).ne']
    have E:=sq_sqrt P.le
    nlinarith only [congrArg (fun x=>cubicWeakMultiplier h (t,φ)*graphRadial h t φ*cos ((q:ℝ)*φ+β)*x) E]

theorem cubic_angular_source_moment_normalized_eq {h : ℝ→ℝ→ℝ}
    (q : ℕ) (β t : ℝ) (T : t∈Ioo (0:ℝ) 1):
    cubicSourceAngularSinMoment h q β t/sqrt (angularWeight t)=
      weakPointwiseSinMoment (fun x=>cubicWeakMultiplier h x*physicalWeightedA h x) q β t := by
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  unfold cubicSourceAngularSinMoment weakPointwiseSinMoment
  rw [←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun φ=>by
    change physicalCubicAngularCurrent h t φ*sin ((q:ℝ)*φ+β)/sqrt (angularWeight t)=
      cubicWeakMultiplier h (t,φ)*physicalWeightedA h (t,φ)*sin ((q:ℝ)*φ+β)
    unfold physicalCubicAngularCurrent linearAngular physicalWeightedA measuredGraphA
    field_simp [(sqrt_pos.mpr W).ne']
    have E:=sq_sqrt W.le
    nlinarith only [congrArg (fun x=>cubicWeakMultiplier h (t,φ)*graphAngular h t φ*sin ((q:ℝ)*φ+β)*x) E]

theorem actual_cubic_source_mode_normalized_memLp {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (q : ℕ) (β : ℝ):
    MemLp (fun t=>cubicSourceRadialCosMoment h q β t/sqrt (radialWeight t)) 2
      (volume.restrict (Ioo (0:ℝ) 1)) ∧
    MemLp (fun t=>cubicSourceAngularSinMoment h q β t/sqrt (angularWeight t)) 2
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let r:=fun x=>cubicWeakMultiplier h x*physicalWeightedR h x
  let a:=fun x=>cubicWeakMultiplier h x*physicalWeightedA h x
  have R:MemLp r 2 diskMeasure:=cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)
  have A:MemLp a 2 diskMeasure:=cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)
  have X0:Integrable (weakPointwiseCosMoment r q β) μ:=actual_global_cos_moment_integrable R q β
  have X1:Integrable (fun t=>(weakPointwiseCosMoment r q β t)^2) μ:=actual_cos_mode_L2 R q β
  have Y0:Integrable (weakPointwiseSinMoment a q β) μ:=by
    rw [actual_global_sin_moment_eq_cos]
    exact actual_global_cos_moment_integrable A q (β-π/2)
  have Y1:Integrable (fun t=>(weakPointwiseSinMoment a q β t)^2) μ:=by
    rw [actual_global_sin_moment_eq_cos]
    exact actual_cos_mode_L2 A q (β-π/2)
  have RX:MemLp (weakPointwiseCosMoment r q β) 2 μ:=(memLp_two_iff_integrable_sq X0.aestronglyMeasurable).mpr X1
  have AX:MemLp (weakPointwiseSinMoment a q β) 2 μ:=(memLp_two_iff_integrable_sq Y0.aestronglyMeasurable).mpr Y1
  constructor
  · apply MemLp.ae_eq ?_ RX
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact (cubic_radial_source_moment_normalized_eq q β t T).symm
  · apply MemLp.ae_eq ?_ AX
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact (cubic_angular_source_moment_normalized_eq q β t T).symm

theorem actual_cubic_source_full_modal_work_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (q : ℕ) (β : ℝ) {v : ℝ→ℝ} (V : radialC2 v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>cubicSourceRadialCosMoment h q β t*deriv v t) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>(q:ℝ)*cubicSourceAngularSinMoment h q β t*v t) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have RC:ContinuousOn (fun t=>sqrt (radialWeight t)*deriv v t) (Ioo (0:ℝ) 1):=by
    intro t T
    exact (((jacobi_radial_weight_d T).continuousAt.sqrt).mul
      ((V t T).2.continuousAt)).continuousWithinAt
  have AC:ContinuousOn (fun t=>(q:ℝ)*sqrt (angularWeight t)*v t) (Ioo (0:ℝ) 1):=by
    intro t T
    exact ((continuousAt_const.mul (jacobi_angular_weight_d T).continuousAt.sqrt).mul
      ((V t T).1.continuousAt)).continuousWithinAt
  have RI:Integrable (fun t=>(sqrt (radialWeight t)*deriv v t)^2) μ:=by
    apply R.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    change radialWeight t*(deriv v t)^2=(sqrt (radialWeight t)*deriv v t)^2
    rw [mul_pow,sq_sqrt P]
  have AI:Integrable (fun t=>((q:ℝ)*sqrt (angularWeight t)*v t)^2) μ:=by
    apply A.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    change (q:ℝ)^2*angularWeight t*(v t)^2=((q:ℝ)*sqrt (angularWeight t)*v t)^2
    rw [mul_pow,mul_pow,sq_sqrt W]
  have RL:MemLp (fun t=>sqrt (radialWeight t)*deriv v t) 2 μ:=
    (memLp_two_iff_integrable_sq (RC.aestronglyMeasurable measurableSet_Ioo)).mpr RI
  have AL:MemLp (fun t=>(q:ℝ)*sqrt (angularWeight t)*v t) 2 μ:=
    (memLp_two_iff_integrable_sq (AC.aestronglyMeasurable measurableSet_Ioo)).mpr AI
  obtain ⟨P,W⟩:=actual_cubic_source_mode_normalized_memLp H B0 D q β
  constructor
  · apply (P.integrable_mul RL).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have N:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    change (cubicSourceRadialCosMoment h q β t/sqrt (radialWeight t))*(sqrt (radialWeight t)*deriv v t)=
      cubicSourceRadialCosMoment h q β t*deriv v t
    field_simp [(sqrt_pos.mpr N).ne']
  · apply (W.integrable_mul AL).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have N:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    change (cubicSourceAngularSinMoment h q β t/sqrt (angularWeight t))*((q:ℝ)*sqrt (angularWeight t)*v t)=
      (q:ℝ)*cubicSourceAngularSinMoment h q β t*v t
    field_simp [(sqrt_pos.mpr N).ne'] <;>ring

#print axioms actual_cubic_source_mode_normalized_memLp
#print axioms actual_cubic_source_full_modal_work_integrable
end AdS4CFT3.DiskQES.Angular
