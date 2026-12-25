import AdS4CFT3.DiskQESAngularSources
import AdS4CFT3.DiskQESAngularEndpointCurrent

/-!
# Uniqueness of the angular QES inverse with the physical singular-end conditions

The pointwise values of totalized quotients at t=0,1 need not be the
physical traces. A smooth interior entropy source has a finite rim
flux and zero axis flux, as genuine one-sided limits. For a difference
of regular solutions the boundary work vanishes at both ends. The
strictly positive Jacobi potential then excludes any remaining
homogeneous contribution, without assuming a variational minimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem physical_fluxes {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j) :
    Tendsto (responseFlux n j) (𝓝[>] 0) (𝓝 (-(toAxis n j 0))) ∧
    Tendsto (responseFlux n j) (𝓝[<] 1) (𝓝 0) := by
  have no0 : (0:ℝ)∉tsupport j := fun H=>(lt_irrefl (0:ℝ)) (S.support H).1
  have no1 : (1:ℝ)∉tsupport j := fun H=>(lt_irrefl (1:ℝ)) (S.support H).2
  have rim : ∀ᶠ t in 𝓝 (0:ℝ),fromRim n j t=0 := by
    filter_upwards [tail_integral_zero no0 (anchorMode n)] with t ht
    unfold fromRim; rw [intervalIntegral.integral_symm,ht,neg_zero]
  have axis : ∀ᶠ t in 𝓝 (1:ℝ),toAxis n j t=0 := tail_integral_zero no1 (U n)
  have C:=((anchor_flux_limit N).neg).mul ((coef_deriv n S 0).2.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  have D:=((axis_current_zero N).neg).mul ((coef_deriv n S 1).1.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
  constructor
  · simp only [neg_one_mul] at C; apply C.congr'
    filter_upwards [rim.filter_mono nhdsWithin_le_nhds] with t ht; simp [responseFlux,ht]
  · simp only [neg_zero,zero_mul] at D; apply D.congr'
    filter_upwards [axis.filter_mono nhdsWithin_le_nhds] with t ht; simp [responseFlux,ht]

structure SourcedMode (n : ℝ) (j : ℝ→ℝ) where
  value : ℝ→ℝ
  slope : ℝ→ℝ
  flux : ℝ→ℝ
  jet : ∀t∈Ioo (0:ℝ) 1,HasDerivAt value (slope t) t
  work : ∀t∈Ioo (0:ℝ) 1,p t*slope t=flux t
  force : ∀t∈Ioo (0:ℝ) 1,HasDerivAt flux (n^2*w t*value t+j t) t

theorem homogeneous_rigidity {n : ℝ} (N : 0<n) (f v F : ℝ→ℝ)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt f (v t) t)
    (J : ∀t∈Ioo (0:ℝ) 1,p t*v t=F t)
    (K : ∀t∈Ioo (0:ℝ) 1,HasDerivAt F (n^2*w t*f t) t)
    (UV : Tendsto (fun t=>f t*F t) (𝓝[>] 0) (𝓝 0))
    (IR : Tendsto (fun t=>f t*F t) (𝓝[<] 1) (𝓝 0)) {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : f x=0 := by
  let e:=fun t=>p t*(v t)^2+n^2*w t*(f t)^2
  let work:=fun t=>f t*F t
  have V (t:ℝ) (T:t∈Ioo (0:ℝ) 1) : HasDerivAt work (e t) t := by
    apply ((D t T).fun_mul (K t T)).congr_deriv; rw [←J t T]; unfold e; ring
  have wp (t:ℝ) (T:t∈Ioo (0:ℝ) 1) : 0<p t ∧ 0<w t :=
    ⟨div_pos (gap T.1.le T.2) (sq_pos_of_pos T.1),one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (gap T.1.le T.2))⟩
  have M : MonotoneOn work (Ioo (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=e) (convex_Ioo _ _)
      (fun t T=>(V t T).continuousAt.continuousWithinAt) (fun t T=>(V t (interior_subset T)).hasDerivWithinAt)
      (by intro t T; obtain ⟨a,b⟩:=wp t (interior_subset T)
          exact add_nonneg (mul_nonneg a.le (sq_nonneg _)) (mul_nonneg (mul_nonneg (sq_nonneg _) b.le) (sq_nonneg _)))
  have Z (t:ℝ) (T:t∈Ioo (0:ℝ) 1) : work t=0 := by
    apply le_antisymm
    · apply ge_of_tendsto IR
      filter_upwards [Ioo_mem_nhdsLT T.2] with y hy; exact M T ⟨T.1.trans hy.1,hy.2⟩ hy.1.le
    · apply le_of_tendsto UV
      filter_upwards [Ioo_mem_nhdsGT T.1] with y hy; exact M ⟨hy.1,hy.2.trans T.2⟩ T hy.2.le
  have ZD : HasDerivAt work 0 x := by
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds X.1 X.2] with t T using Z t T
  have eq:= (V x X).unique ZD
  by_contra nf
  have strict : 0<e x := add_pos_of_nonneg_of_pos (mul_nonneg (wp x X).1.le (sq_nonneg _))
    (mul_pos (mul_pos (sq_pos_of_pos N) (wp x X).2) (sq_pos_of_ne_zero nf))
  exact strict.ne' eq

theorem unique_regular_response {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    (F : SourcedMode n j) (Q A : ℝ)
    (pinned : Tendsto F.value (𝓝[>] 0) (𝓝 0)) (charge : Tendsto F.flux (𝓝[>] 0) (𝓝 Q))
    (regular : Tendsto F.value (𝓝[<] 1) (𝓝 A)) (noflux : Tendsto F.flux (𝓝[<] 1) (𝓝 0))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : F.value t=response n j t := by
  obtain ⟨R0,R1⟩:=physical_anchors N S; obtain ⟨U0,U1⟩:=physical_fluxes N S
  have D (x:ℝ) (h:x∈Ioo (0:ℝ) 1) : HasDerivAt (responseFlux n j) (n^2*w x*response n j x+j x) x := by
    apply (response_equation N S h).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy using (response_current n S hy).symm
  apply sub_eq_zero.mp
  apply homogeneous_rigidity (zero_lt_one.trans N) (fun x=>F.value x-response n j x)
    (fun x=>F.slope x-responseSlope n j x) (fun x=>F.flux x-responseFlux n j x) _ _ _ _ _ T
  · intro x h; exact (F.jet x h).fun_sub (response_deriv n S h)
  · intro x h; have C:=response_current n S h; rw [(response_deriv n S h).deriv] at C
    rw [mul_sub,F.work x h,C]
  · intro x h; apply ((F.force x h).fun_sub (D x h)).congr_deriv; ring
  · simpa only [sub_self,zero_mul] using (pinned.sub R0).mul (charge.sub U0)
  · simpa only [sub_self,mul_zero] using (regular.sub R1).mul (noflux.sub U1)

#print axioms physical_fluxes
#print axioms unique_regular_response
end AdS4CFT3.DiskQES.Angular
