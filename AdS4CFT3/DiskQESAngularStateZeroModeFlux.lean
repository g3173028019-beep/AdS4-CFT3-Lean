import AdS4CFT3.DiskQESAngularStateModePositiveAxisFlux

/-!
# Genuine zero-mode natural axis current for arbitrary L² state force
The q=0 mode has exact radial flux derivative −F_0.
Because the actual physical radial energy is finite,
the linearly degenerate axis excludes a nonzero flux
limit: otherwise p(v′)² would not be integrable.
Thus the actual natural radial current is exactly the
tail integral of the given L² source. The zero-mode
height is not artificially required to vanish at the
axis, which is the regular radial QES branch.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_zero_mode_axis_flux_zero {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : IntegrableOn F (Ioo (0:ℝ) 1) volume):
    Tendsto (fun t=>radialWeight t*deriv v t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let J:=fun t=>radialWeight t*deriv v t
  have FI:IntervalIntegrable F volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr F0
  have E:∀r s,0 < r → r ≤ s → s < 1 → J s-J r=∫t in r..s,-F t:=by
    intro r s R RS S
    have A:=V.fluxInterval r s R RS S
    simpa [J] using A
  obtain ⟨ℓ,L⟩:=actual_integral_flux_axis_limit FI.neg E
  have L1:Tendsto (fun t=>J (1-t)^2) (𝓝[>] (0:ℝ)) (𝓝 (ℓ^2)):=(L.comp actual_reflect_axis_from_rim).pow 2
  have J0:IntervalIntegrable (fun t=>radialWeight t*(deriv v t)^2) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr R
  have J1:IntervalIntegrable (fun t=>radialWeight (1-t)*(deriv v (1-t))^2) volume 0 1:=by
    simpa only [sub_self,sub_zero] using (J0.comp_sub_left 1).symm
  have K:IntegrableOn (fun t=>radialWeight (1-t)*(deriv v (1-t))^2) (Ioo (0:ℝ) (1/2)) volume:=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J1).mono_set (Ioo_subset_Ioo_right (by norm_num))
  have L2:Tendsto (fun t=>radialWeight (1-t)*(radialWeight (1-t)*(deriv v (1-t))^2)) (𝓝[>] (0:ℝ)) (𝓝 (ℓ^2)):=by
    apply L1.congr
    intro t
    unfold J
    ring
  have N:=integrable_linearly_degenerate_flux_zero (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<8)
    K (fun t T=>physical_radial_weight_reflected_axis_upper T) L2
  have Z:ℓ=0:=sq_eq_zero_iff.mp N
  rwa [Z] at L

theorem actual_state_zero_mode_tail_current {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : IntegrableOn F (Ioo (0:ℝ) 1) volume) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialWeight t*deriv v t=∫s in t..1,F s := by
  let J:=fun t=>radialWeight t*deriv v t
  have L:=actual_state_zero_mode_axis_flux_zero V R F0
  have I:IntervalIntegrable F volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr F0
  have I0:IntervalIntegrable F volume t 1:=I.mono_set (by rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left T.1.le)
  have C:ContinuousOn (fun s=>∫x in t..s,F x) (Icc t 1):=by
    simpa only [uIcc_of_le T.2.le] using intervalIntegral.continuousOn_primitive_interval' I0 (a:=t) left_mem_uIcc
  have M:Tendsto (fun s=>∫x in t..s,F x) (𝓝[<] (1:ℝ)) (𝓝 (∫x in t..1,F x)):=
    (C 1 ⟨T.2.le,le_rfl⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT T.2))
  have M0:Tendsto (fun s=>J s+(∫x in t..s,F x)) (𝓝[<] (1:ℝ)) (𝓝 (∫x in t..1,F x)):=by
    simpa only [zero_add] using L.add M
  have K:Tendsto (fun s=>J s+(∫x in t..s,F x)) (𝓝[<] (1:ℝ)) (𝓝 (J t)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT T.2] with s S
    have E:=V.fluxInterval t s T.1 S.1.le S.2
    simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_sub,intervalIntegral.integral_neg] at E
    change J s-J t= -∫x in t..s,F x at E
    linarith only [E]
  exact tendsto_nhds_unique K M0

#print axioms actual_state_zero_mode_tail_current
end AdS4CFT3.DiskQES.Angular
