import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticHomogeneous
import AdS4CFT3.HydroElectricRNHomogeneousStaticMaster
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# Unique strong homogeneous static optical field at extremality

The k=s=0 optical root has positive ordinary potential
12u² on the open exterior. Its raw static energy flux
dot(Y,fY′) is strictly increasing for a nonzero field,
and both endpoint fluxes vanish for homogeneous UV source
and strong EF regularity. This treats the exceptional
frequency directly, not by taking a hot or frequency limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def rawOpticalFlux (Y D:ℝ→ℂ) (u:ℝ):ℝ:=dot (Y u) ((f 3 u:ℂ)*D u)

lemma raw_optical_flux_deriv {Y D:ℝ→ℂ} (A:RegularEF 3 0 0 0 Y D)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (rawOpticalFlux Y D)
      (f 3 u*normSq (D u)+12*u^2*normSq (Y u)) u:=by
  obtain ⟨Z,YD,ZD,E⟩:=A.equation u U
  have P:HasDerivAt (fun v=>(f 3 v:ℂ)*D v) ((12:ℂ)*(u:ℂ)^2*Y u) u:=by
    apply ((fp_is_deriv 3 u).ofReal_comp.fun_mul ZD).congr_deriv
    unfold V at E;push_cast at E
    norm_num at E ⊢
    linear_combination (norm:=ring) E
  apply (dotD YD P).congr_deriv
  unfold dot
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  norm_num [pow_two]
  ring

lemma raw_optical_flux_nonnegative {u:ℝ} (U:u∈Ioo 0 1) (Y D:ℂ):
    0≤f 3 u*normSq D+12*u^2*normSq Y:=
  add_nonneg (mul_nonneg (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).le (normSq_nonneg _))
    (mul_nonneg (by positivity) (normSq_nonneg _))

theorem no_extremal_homogeneous_static_optical {Y D:ℝ→ℂ} (A:RegularEF 3 0 0 0 Y D)
    (src:Y 0=0):EqOn Y 0 (Icc 0 1):=by
  have L:=end_left A.fieldC
  rw [src] at L
  have F0:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have F1:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [f] using (fp_is_deriv 3 1).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[<](1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have UV:Tendsto (rawOpticalFlux Y D) (𝓝[>](0:ℝ)) (𝓝 0):=by
    unfold rawOpticalFlux
    simpa [dot] using dot_limit L (F0.mul (end_left A.slopeC))
  have IR:Tendsto (rawOpticalFlux Y D) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold rawOpticalFlux
    simpa [dot] using dot_limit (end_right A.fieldC) (F1.mul (end_right A.slopeC))
  have M:MonotoneOn (rawOpticalFlux Y D) (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro u U;exact (raw_optical_flux_deriv A U).continuousAt.continuousWithinAt
    · intro u U;exact (raw_optical_flux_deriv A (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      rw [(raw_optical_flux_deriv A (interior_subset U)).deriv]
      exact raw_optical_flux_nonnegative (interior_subset U) _ _
  have zero:=zero_from_endpoints M UV IR
  have y:∀u∈Ioo (0:ℝ) 1,Y u=0:=by
    intro u U
    by_contra h
    have Q:0<normSq (Y u):=lt_of_le_of_ne (normSq_nonneg _) (fun e=>h (normSq_eq_zero.mp e.symm))
    have pos:0<f 3 u*normSq (D u)+12*u^2*normSq (Y u):=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).le (normSq_nonneg _))
        (mul_pos (by positivity [U.1]) Q)
    have D0:HasDerivAt (rawOpticalFlux Y D) 0 u:=by
      apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
      exact zero x X
    exact pos.ne' ((raw_optical_flux_deriv A U).unique D0)
  intro u U
  rcases U.1.eq_or_lt with h|h
  · subst u;exact src
  rcases U.2.eq_or_lt with h'|h'
  · subst u
    apply tendsto_nhds_unique (end_right A.fieldC)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (y u U).symm
  · exact y u ⟨h,h'⟩

theorem actual_extremal_static_optical_closed_form {Y D:ℝ→ℂ} (A:RegularEF 3 0 0 0 Y D)
    {R:ℂ} (src:Y 0=R):
    EqOn Y (HomogeneousStatic.optical 3 R) (Icc 0 1)∧
    EqOn D (fun _=>HomogeneousStatic.opticalD 3 R) (Icc 0 1):=by
  let O:=HomogeneousStatic.actual_polynomial_regular (by norm_num:0≤(3:ℝ)) R
  have Z:=no_extremal_homogeneous_static_optical (A.sub O) (by simpa [HomogeneousStatic.optical] using sub_eq_zero.mpr src)
  have E:EqOn Y (HomogeneousStatic.optical 3 R) (Icc 0 1):=fun u U=>sub_eq_zero.mp (Z U)
  exact ⟨E,fun u U=>slope_eqOn A O E U⟩

theorem extremal_static_optical_exact_response {Y D:ℝ→ℂ} (A:RegularEF 3 0 0 0 Y D)
    {R:ℂ} (src:Y 0=R):
    D 0= -R ∧Y 1=0:=by
  have E:=actual_extremal_static_optical_closed_form A src
  constructor
  · have H:=E.2 (show (0:ℝ)∈Icc 0 1 by norm_num)
    norm_num [HomogeneousStatic.opticalD,HomogeneousStatic.gamma] at H
    exact H
  · have H:=E.1 (show (1:ℝ)∈Icc 0 1 by norm_num)
    norm_num [HomogeneousStatic.optical,HomogeneousStatic.gamma] at H
    exact H

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
