import AdS4CFT3.EinsteinCornerRayCutoff
import AdS4CFT3.EinsteinCornerSmoothAngle

/-!
# Universal corner logarithm from the regulated wedge area

Write X=ρmax/ε and s=log(HX). A fixed λ∈[0,1] corresponds to the
physical radius ρ=(ε/H)exp(s λ), so dρ/ρ=s dλ. This permits one
dominated limit on a fixed interval, even at the shrinking ray at
λ=0. The area law is the actual perimeter of the two straight sides.
The finite additive constant from the outer radial cap is not
universal. Only the classical Einstein RT prescription on this
scale-invariant connected wedge saddle is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.EinsteinCorner

def scaledRadius (H s v : ℝ) := H⁻¹*exp (s*v)
def regulated (H s : ℝ) := s*∫v in (0:ℝ)..1,ray H (scaledRadius H s v)
def entropy (L G H s : ℝ) := L^2/(2*G)*regulated H s

theorem radius_jet (H s t : ℝ) : HasDerivAt (scaledRadius H s) (s*scaledRadius H s t) t := by
  apply ((((hasDerivAt_id' t).const_mul s).exp).const_mul H⁻¹).congr_deriv
  unfold scaledRadius; ring

theorem radial_perimeter (H s : ℝ) :
    s*(∫t in (0:ℝ)..1,scaledRadius H s t)=H⁻¹*exp s-H⁻¹ := by
  rw [←intervalIntegral.integral_const_mul]
  have C : Continuous (fun t=>s*scaledRadius H s t) := by unfold scaledRadius; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>radius_jet H s t) (C.intervalIntegrable _ _)]
  simp [scaledRadius]

theorem radius_inside {H s t : ℝ} (P : 0<H) (S : 0≤s) (T : 0≤t) :
    H⁻¹≤scaledRadius H s t := by
  unfold scaledRadius
  exact le_mul_of_one_le_right (inv_pos.mpr P).le (one_le_exp (mul_nonneg S T))

theorem radius_far {H t : ℝ} (P : 0<H) (T : 0<t) :
    Tendsto (fun s=>scaledRadius H s t) atTop atTop := by
  apply tendsto_atTop.2; intro b
  have J : Tendsto (fun s:ℝ=>s*t) atTop atTop := tendsto_id.atTop_mul_const T
  have K:= (tendsto_exp_atTop.comp J).eventually_ge_atTop (b*H)
  filter_upwards [K] with s S
  change b≤H⁻¹*exp (s*t)
  rw [←div_eq_inv_mul]; exact (le_div_iff₀ P).mpr S

theorem log_average {H : ℝ} (P : 0<H) :
    Tendsto (fun s:ℝ=>∫t in (0:ℝ)..1,ray H (scaledRadius H s t)-scaledRadius H s t)
      atTop (𝓝 (-finitePart H)) := by
  let f:=fun (s t:ℝ)=>ray H (scaledRadius H s t)-scaledRadius H s t
  have C (s : ℝ) : Continuous (f s) :=
    ((ray_continuous H).comp (by unfold scaledRadius; fun_prop)).sub (by unfold scaledRadius; fun_prop)
  have A : Tendsto (fun s=>∫t in (0:ℝ)..1,f s t) atTop (𝓝 (∫_t in (0:ℝ)..1,-finitePart H)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>H⁻¹+finitePart H)
    · exact Eventually.of_forall fun s=>(C s).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with s S
      apply ae_of_all _; intro t T; rw [uIoc_of_le zero_le_one] at T
      change ‖ray H (scaledRadius H s t)-scaledRadius H s t‖≤_
      rw [Real.norm_eq_abs]; exact bound_ray P (radius_inside P S T.1.le)
    · exact intervalIntegrable_const
    · apply ae_of_all _; intro t T; rw [uIoc_of_le zero_le_one] at T
      exact (ray_asymptote P).comp (radius_far P T.1)
  simpa using A

theorem actual_corner_logarithm {H : ℝ} (P : 0<H) (L G : ℝ) :
    Tendsto (fun s:ℝ=>(entropy L G H s-L^2/(2*G)*scaledRadius H s 1)/s)
      atTop (𝓝 (-coefficient L G H)) := by
  have K:=((log_average P).sub ((tendsto_inv_atTop_zero).const_mul H⁻¹)).const_mul (L^2/(2*G))
  rw [mul_zero,sub_zero,mul_neg] at K
  apply K.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  have h : Continuous (scaledRadius H s) := by unfold scaledRadius; fun_prop
  change L^2/(2*G)*((∫t in (0:ℝ)..1,ray H (scaledRadius H s t)-scaledRadius H s t)-H⁻¹*s⁻¹)=_
  rw [intervalIntegral.integral_sub (f:=fun t=>ray H (scaledRadius H s t)) (g:=scaledRadius H s) (μ:=volume) (((ray_continuous H).comp h).intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  have R:=radial_perimeter H s
  unfold entropy regulated; rw [show scaledRadius H s 1=H⁻¹*exp s by simp [scaledRadius] ]
  rw [←div_eq_mul_inv (H⁻¹) s,eq_div_iff S.ne',mul_assoc,sub_mul,div_mul_cancel₀ _ S.ne']
  linear_combination (norm:=ring_nf) -(L^2/(2*G))*R

theorem smooth_angle_coefficient (L G : ℝ) :
    Tendsto (fun u:ℝ=>coefficient L G u⁻¹/(π-opening u)^2)
      (𝓝[>] 0) (𝓝 (L^2/(8*π*G))) := by
  have S:=((smooth_area L G).comp (tendsto_inv_nhdsGT_zero)).div (smooth_deficit.pow 2) (pow_ne_zero 2 pi_pos.ne')
  have V : (π*L^2/(8*G))/π^2=L^2/(8*π*G) := by
    by_cases Z : G=0
    · simp [Z]
    · field_simp [pi_pos.ne',Z] <;> ring
  rw [V] at S; apply S.congr'
  filter_upwards [self_mem_nhdsWithin] with u (P:0<u)
  change (u⁻¹^2*coefficient L G u⁻¹)/((π-opening u)/u)^2=_
  by_cases W : π-opening u=0
  · simp [W]
  · field_simp [P.ne',W] <;> ring

#print axioms actual_corner_logarithm
#print axioms smooth_angle_coefficient
end AdS4CFT3.EinsteinCorner
