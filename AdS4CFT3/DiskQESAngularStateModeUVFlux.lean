import AdS4CFT3.DiskQESAngularActualIntegralFluxEndpoint
import AdS4CFT3.DiskQESAngularGlobalStateModalACResponse

/-!
# Actual L² state mode UV flux and normalizable t³ coefficient
A true measured weak height Hardy bound supplies
|v|=O(t^(3/2)), hence wv is actually integrable on
the physical rim strip. The full L² state source has
integrable projected moment there too. Its true AC
flux primitive has a finite UV limit. The C¹ radial
height and true zero rim trace then give the actual
normalizable coefficient v/t³→ℓ/3, including q=0.
No pointwise C² state source assumption is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_measured_rim_weighted_integrable {v : ℝ→ℝ} (VC : ContinuousOn v (Ioo (0:ℝ) 1))
    {C : ℝ} (C0 : 0≤C) (B : ∀t∈Ioo (0:ℝ) (1/2),(v t)^2≤C*t^3):
    IntegrableOn (fun t=>angularWeight t*v t) (Ioo (0:ℝ) (1/2)) volume := by
  let K:=sqrt C
  have R:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have I:IntegrableOn (fun t:ℝ=>(4/3)*K*t^(-(1/2:ℝ))) (Ioo (0:ℝ) (1/2)) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (R.const_mul _)
  have Z:Ioo (0:ℝ) (1/2)⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right (by norm_num)
  have WC:ContinuousOn angularWeight (Ioo (0:ℝ) (1/2)):=fun t T=>(jacobi_angular_weight_d (Z T)).continuousAt.continuousWithinAt
  apply I.mono' ((WC.mul (VC.mono Z)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos (Z T)))
  have S:sqrt (C*t^3)=K*t*sqrt t:=by
    rw [sqrt_mul C0]
    unfold K
    rw [pow_succ,sqrt_mul (sq_nonneg t),sqrt_sq T.1.le]
    ring
  have A:|v t|≤K*t*sqrt t:=by rw [←S,←sqrt_sq_eq_abs];exact sqrt_le_sqrt (B t T)
  change ‖angularWeight t*v t‖≤(4/3)*K*t^(-(1/2:ℝ))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg W.le]
  calc
    _≤((4/3)/t^2)*(K*t*sqrt t):=mul_le_mul (physical_angular_weight_rim_sharp (Z T) T.2.le) A (abs_nonneg _) (by positivity)
    _=(4/3)*K*t^(-(1/2:ℝ)):=by
      rw [rpow_neg T.1.le,←sqrt_eq_rpow]
      field_simp [T.1.ne',(sqrt_pos.mpr T.1).ne']
      rw [sq_sqrt T.1.le];ring

theorem actual_state_mode_flux_normalizable_height_coefficient {u : ℝ→ℝ}
    (U : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ u t)
    (H : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0)) {ℓ : ℝ}
    (F : Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ)):
    Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) := by
  have G:Continuous ang:=by unfold ang;fun_prop
  have G0:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have A:=G.continuousAt (x:=(0:ℝ)) |>.tendsto
    simpa [ang] using A.mono_left (show (𝓝[>] (0:ℝ))≤𝓝 0 from nhdsWithin_le_nhds)
  have Z:Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=by
    have L:=F.div G0 (by norm_num)
    rw [div_one] at L
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change radialWeight t*deriv u t/ang t=deriv u t/t^2
    unfold radialWeight
    field_simp [T.1.ne',(ang_pos T).ne'] <;>ring
  refine ⟨Z,?_⟩
  have V:Tendsto (fun t=>deriv u t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)):=by
    apply (Z.div_const 3).congr
    intro t;ring
  have K:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have K0:=K.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at K0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num) (fun t T=>(U t T).hasDerivAt) _ _ H K0 V
  · intro t T
    convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

theorem actual_state_mode_uv_flux {q : ℕ} {F f g v : ℝ→ℝ} (V : GlobalStatePhysicalMode q F f g v)
    (I : IntegrableOn F (Ioo (0:ℝ) 1) volume)
    (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {C : ℝ} (C0 : 0≤C)
    (B : ∀t∈Ioo (0:ℝ) (1/2),(v t)^2≤C*t^3):
    ∃ℓ:ℝ,Tendsto (fun t=>radialWeight t*deriv v t) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) := by
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have A:=actual_measured_rim_weighted_integrable VC C0 B
  have F0:IntegrableOn F (Ioo (0:ℝ) (1/2)) volume:=I.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have D:IntervalIntegrable (fun t=>(q:ℝ)^2*angularWeight t*v t-F t) volume 0 (1/2):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr (by
      have I0:IntegrableOn (fun t=>(q:ℝ)^2*(angularWeight t*v t)-F t) (Ioo (0:ℝ) (1/2)) volume:=(A.const_mul ((q:ℝ)^2)).sub F0
      simpa only [mul_assoc] using I0)
  obtain ⟨ℓ,FL⟩:=actual_integral_flux_rim_limit (by norm_num : (0:ℝ)<1/2) D
    (fun r s R RS S=>V.fluxInterval r s R RS (S.trans (by norm_num)))
  obtain ⟨D0,D1⟩:=actual_state_mode_flux_normalizable_height_coefficient (fun t T=>(V.C1 t T).1) L FL
  exact ⟨ℓ,FL,D0,D1⟩

#print axioms actual_state_mode_uv_flux
end AdS4CFT3.DiskQES.Angular
