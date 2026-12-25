import AdS4CFT3.DiskQESCovariantRadialJacobiGlobalModeFluxEnergy
import AdS4CFT3.DiskQESAngularActualIntegralFluxEndpoint

/-! # Genuine physical radial flux axis rigidity

A continuous interior flux with finite inverse physical
radial-weight energy cannot have a nonzero finite axis
limit. Near the axis that weight has the same logarithmic
divergence as the physical angular weight. An actual
cutoff on the outer half disk allows reuse of the verified
angular divergence theorem with the exact comparison.
No artificial zero flux boundary condition is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem axis_angular_inverse_radial_compare {t:ℝ} (T:t∈Ioo (1/2:ℝ) 1):
    angularWeight t≤16/radialWeight t:=by
  have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
  have P:0<radialWeight t:=div_pos (ang_pos T0) (sq_pos_of_pos T0.1)
  have E:angularWeight t*radialWeight t=1/t^4:=by
    unfold angularWeight radialWeight
    field_simp [T0.1.ne',(ang_pos T0).ne']
  apply (le_div_iff₀ P).2
  rw [E]
  apply (div_le_iff₀ (pow_pos T0.1 4)).2
  have L:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) T.1.le 4
  linarith only [L]

theorem actual_inverse_radial_energy_axis_limit_zero {P:ℝ→ℝ} (PC:ContinuousOn P (Ioo (0:ℝ) 1))
    (E:IntegrableOn (fun t=>(P t)^2/radialWeight t) (Ioo (0:ℝ) 1) volume)
    {ℓ:ℝ} (L:Tendsto P (𝓝[<] (1:ℝ)) (𝓝 ℓ)):
    ℓ=0:=by
  let c:ℝ→ℝ:=(Ioi (1/2:ℝ)).indicator P
  have C:AEStronglyMeasurable c (volume.restrict (Ioo (0:ℝ) 1)):=
    (PC.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioi
  have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
  have I:IntegrableOn (fun t=>angularWeight t*(c t)^2) (Ioo (0:ℝ) 1) volume:=by
    apply (E.const_mul 16).mono' (W.aestronglyMeasurable.mul (C.pow 2))
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have A:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    have R:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    change ‖angularWeight t*(c t)^2‖≤16*((P t)^2/radialWeight t)
    rw [Real.norm_of_nonneg (mul_nonneg A (sq_nonneg _))]
    by_cases H:(1/2:ℝ)<t
    · rw [show c t=P t from indicator_of_mem H _]
      have B:=mul_le_mul_of_nonneg_right (axis_angular_inverse_radial_compare ⟨H,T.2⟩) (sq_nonneg (P t))
      linarith only [B,mul_comm (16/radialWeight t) ((P t)^2),
        show (16/radialWeight t)*(P t)^2=16*((P t)^2/radialWeight t) by ring]
    · rw [show c t=0 from indicator_of_notMem H _,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
      positivity
  have LC:Tendsto c (𝓝[<] (1:ℝ)) (𝓝 ℓ):=by
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1)] with t T
    exact (indicator_of_mem T.1 _).symm
  have M:Tendsto (fun t:ℝ=>(c (1-t))^2) (𝓝[>] (0:ℝ)) (𝓝 (ℓ^2)):=
    (LC.pow 2).comp actual_reflect_axis_from_rim
  have A:IntegrableOn (fun t=>(1:ℝ)^2*angularWeight t*(c t)^2) (Ioo (0:ℝ) 1) volume:=by
    simpa only [one_pow,one_mul] using I
  have Z:=actual_finite_positive_mode_axis_squared_zero (q:=1) (by decide) M (by exact A)
  exact sq_eq_zero_iff.mp Z

theorem actual_radial_flux_axis_tail_identity {P G:ℝ→ℝ}
    (I:IntervalIntegrable G volume 0 1)
    (D : ∀ r s : ℝ, 0 < r → r ≤ s → s < 1 → P s - P r = (∫x in r..s, G x))
    (L:Tendsto P (𝓝[<] (1:ℝ)) (𝓝 0))
    {r:ℝ} (R:r∈Ioo (0:ℝ) 1):
    P r= -(∫x in r..1,G x):=by
  have J:IntervalIntegrable G volume r 1:=I.mono_set (by
    rw [uIcc_of_le R.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left R.1.le)
  have C:ContinuousOn (fun t=>∫x in r..t,G x) (Icc r 1):=by
    simpa only [uIcc_of_le R.2.le] using intervalIntegral.continuousOn_primitive_interval' J (a:=r) left_mem_uIcc
  have T0:Tendsto (fun t=>∫x in r..t,G x) (𝓝[<] (1:ℝ)) (𝓝 (∫x in r..1,G x)):=by
    apply (C 1 ⟨R.2.le,le_rfl⟩).mono_left
    exact nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT R.2) Ioo_subset_Icc_self)
  have T1:Tendsto (fun t=>P t-P r) (𝓝[<] (1:ℝ)) (𝓝 (∫x in r..1,G x)):=by
    apply T0.congr'
    filter_upwards [Ioo_mem_nhdsLT R.2] with s S
    exact (D r s R.1 S.1.le S.2).symm
  have E:=tendsto_nhds_unique (L.sub_const (P r)) T1
  linarith only [E]

#print axioms actual_inverse_radial_energy_axis_limit_zero
#print axioms actual_radial_flux_axis_tail_identity
end AdS4CFT3.DiskQES.Covariant
