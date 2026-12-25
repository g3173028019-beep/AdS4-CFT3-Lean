import AdS4CFT3.DiskQESAngularGlobalStateModalACResponse
import AdS4CFT3.DiskQESAngularFiniteModeRimHardySharp
import AdS4CFT3.DiskQESAngularStateModePositiveAxisFlux

/-!
# Sharper true Hardy and uniform estimates for C¹ L²-state modes
A true C¹ radial state mode has enough regularity for
the weighted Hardy bound; differentiability of its slope
is unnecessary. Direct weighted L² Cauchy-Schwarz on
the physical interval (0,t) and actual UV anchor give
|v(t)|² ≤ (4/9)E_radial t³ for t≤1/2. For positive q,
the true product-energy inequality gives the uniform
full chart bound q |v(t)|²≤E_q. This is the analytic
basis for summing the genuine weak-state Fourier heights.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_state_C1_rim_hardy {q : ℕ} {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v) (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    {t : ℝ} (T : 0<t) (T1 : t≤1/2):
    (v t)^2≤(∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2)*(4/9)*t^3 := by
  let μ:=volume.restrict (Ioo (0:ℝ) t)
  let f0:=fun x=>sqrt (radialWeight x)*deriv v x
  let g0:=fun x=>(sqrt (radialWeight x))⁻¹
  have Z:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right (T1.trans (by norm_num))
  have PC:ContinuousOn radialWeight (Ioo (0:ℝ) t):=fun x X=>(jacobi_radial_weight_d (Z X)).continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv v) (Ioo (0:ℝ) t):=fun x X=>(V.C1 x (Z X)).2.continuousWithinAt
  have P:∀x∈Ioo (0:ℝ) t,0<radialWeight x:=fun x X=>div_pos (ang_pos (Z X)) (sq_pos_of_pos (Z X).1)
  have FC:ContinuousOn f0 (Ioo (0:ℝ) t):=PC.sqrt.mul DC
  have GC:ContinuousOn g0 (Ioo (0:ℝ) t):=PC.sqrt.inv₀ (fun x X=>(sqrt_pos.mpr (P x X)).ne')
  have FE: (fun x=>f0 x^2)=ᵐ[μ] fun x=>radialWeight x*(deriv v x)^2:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
    unfold f0
    rw [mul_pow,sq_sqrt (P x X).le]
  have FI:MemLp f0 2 μ:=(memLp_two_iff_integrable_sq (FC.aestronglyMeasurable measurableSet_Ioo)).mpr
    ((R.mono_set Z).congr FE.symm)
  have GE: (fun x=>g0 x^2)=ᵐ[μ] fun x=>(radialWeight x)⁻¹:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
    unfold g0
    rw [inv_pow,sq_sqrt (P x X).le]
  have J:IntegrableOn (fun x=>(4/3:ℝ)*x^2) (Ioo (0:ℝ) t) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.le).mp ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
  have H:IntegrableOn (fun x=>(radialWeight x)⁻¹) (Ioo (0:ℝ) t) volume:=by
    apply J.mono' ((PC.inv₀ (fun x X=>(P x X).ne')).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
    change |(radialWeight x)⁻¹|≤(4/3)*x^2
    rw [abs_of_nonneg (inv_nonneg.mpr (P x X).le)]
    exact physical_inverse_radial_weight_rim_sharp (Z X) (X.2.le.trans T1)
  have GI:MemLp g0 2 μ:=(memLp_two_iff_integrable_sq (GC.aestronglyMeasurable measurableSet_Ioo)).mpr (H.congr GE.symm)
  have EQ:(fun x=>f0 x*g0 x)=ᵐ[μ] deriv v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
    unfold f0 g0
    field_simp [(sqrt_pos.mpr (P x X)).ne'] <;>ring
  have D:IntervalIntegrable (deriv v) volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.le).mpr ((FI.integrable_mul GI).congr EQ)
  have VAL:(∫x,deriv v x ∂μ)=v t:=by
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto T
      (fun x X=>(V.C1 x (Z X)).1.hasDerivAt) D L
      ((V.C1 t ⟨T,T1.trans_lt (by norm_num)⟩).1.continuousAt.continuousWithinAt.tendsto)
    rw [sub_zero,intervalIntegral.integral_of_le T.le,integral_Ioc_eq_integral_Ioo] at E
    exact E
  have A:=integral_real_cauchy_sq FI GI
  rw [integral_congr_ae EQ,VAL,integral_congr_ae FE,integral_congr_ae GE] at A
  have R0:(∫x,radialWeight x*(deriv v x)^2 ∂μ)≤∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2:=by
    apply setIntegral_mono_set R
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
      exact mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
    · exact ae_of_all _ Z
  have G0:(∫x,(radialWeight x)⁻¹ ∂μ)≤(4/9)*t^3:=by
    have E:=setIntegral_mono_on H J measurableSet_Ioo (fun x X=>physical_inverse_radial_weight_rim_sharp (Z X) (X.2.le.trans T1))
    have K:(∫x in Ioo (0:ℝ) t, (4/3:ℝ)*x^2)=(4/9)*t^3:=by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le T.le,intervalIntegral.integral_const_mul,integral_pow]
      ring
    exact E.trans_eq K
  have GN:0≤∫x,(radialWeight x)⁻¹ ∂μ:=setIntegral_nonneg measurableSet_Ioo fun x X=>inv_nonneg.mpr (P x X).le
  have RN:0≤∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2:=setIntegral_nonneg measurableSet_Ioo fun x X=>
    mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
  exact A.trans ((mul_le_mul R0 G0 GN RN).trans_eq (by ring))

theorem actual_state_positive_uniform_energy_height {q : ℕ} (Q : 0<q) {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v) (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (q:ℝ)*(v t)^2≤∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2+(q:ℝ)^2*angularWeight x*(v x)^2 := by
  have J:=actual_state_modal_height_product_integrable Q V R A
  have J0:IntervalIntegrable (fun x=>2*(q:ℝ)*(v x*deriv v x)) volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.1.le).mpr
    ((J.mono_set (Ioo_subset_Ioo_right T.2.le)).const_mul _)
  have D:∀x∈Ioo (0:ℝ) t,HasDerivAt (fun s=>(q:ℝ)*(v s)^2) (2*(q:ℝ)*(v x*deriv v x)) x:=by
    intro x X
    apply (((V.C1 x (Ioo_subset_Ioo_right T.2.le X)).1.hasDerivAt.pow 2).const_mul (q:ℝ)).congr_deriv
    ring
  have L0:Tendsto (fun x=>(q:ℝ)*(v x)^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using (L.pow 2).const_mul (q:ℝ)
  have L1:Tendsto (fun x=>(q:ℝ)*(v x)^2) (𝓝[<] t) (𝓝 ((q:ℝ)*(v t)^2)):=
    (((V.C1 t T).1.continuousAt.pow 2).const_mul _).continuousWithinAt
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto T.1 D J0 L0 L1
  rw [sub_zero,intervalIntegral.integral_of_le T.1.le,integral_Ioc_eq_integral_Ioo] at E
  rw [←E]
  have K:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right T.2.le
  have H:IntegrableOn (fun x=>radialWeight x*(deriv v x)^2+(q:ℝ)^2*angularWeight x*(v x)^2) (Ioo (0:ℝ) 1) volume:=R.add A
  apply (setIntegral_mono_on (J0.1.mono_set Ioo_subset_Ioc_self) (H.mono_set K) measurableSet_Ioo ?_).trans
    (setIntegral_mono_set H ?_ (ae_of_all _ K))
  · intro x X
    have B:=positive_mode_physical_product_bound Q (deriv v x) (v x) (K X)
    have C:=mul_le_mul_of_nonneg_left (le_abs_self (deriv v x*v x)) (by positivity : 0≤2*(q:ℝ))
    nlinarith only [B,C]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
    exact add_nonneg (mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le) (sq_nonneg _))

#print axioms actual_state_C1_rim_hardy
#print axioms actual_state_positive_uniform_energy_height
end AdS4CFT3.DiskQES.Angular
