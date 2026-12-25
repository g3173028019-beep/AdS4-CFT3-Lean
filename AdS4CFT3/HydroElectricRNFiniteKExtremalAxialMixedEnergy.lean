import AdS4CFT3.HydroElectricRNFiniteKMixedInteriorEnergy
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSpectrum
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# True extremal mixed transverse positive energy

The exact signed-charge transverse deformation shifts only
the metric momentum. The established positive quadratic
form K|Y−muA/K|²+K|A|² applies without a simple horizon
root; at extremality f>0 throughout the open exterior.
The true optical phase and actual EF slopes give the
physical UV and vanishing true causal horizon fluxes.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

theorem ext_mixed_energyD {K m u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (B:MixedSch 3 K m s Y P A Q) (U:u∈Ioo 0 1):
    HasDerivAt (mixedEnergyFlux 3 s Y P A Q)
      (s.re*mixedEnergyDensity 3 K m u s (Y u) (P u) (A u) (Q u)) u:=by
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  have dY:=B.fieldY u U
  have dA:=B.fieldA u U
  have D:= (B.momY u U).fun_sub ((dD (a:=3) U.1.ne').ofReal_comp.fun_mul dY)
  apply ((dotD (dY.const_mul s) D).fun_add (dotD (dA.const_mul s) (B.momA u U))).congr_deriv
  unfold mixedEnergyDensity dot d dd mixY mixA V c0
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_div,pow_two]
  push_cast
  field_simp [F.ne',U.1.ne',K0.ne']
  unfold fp
  linear_combination (norm:=ring) -s.re*(f 3 u)^3*u^8*K^3*((A u).re^2+(A u).im^2)*charge

lemma ext_mixed_flux_monotone {K m:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (B:MixedSch 3 K m s Y P A Q) (S:0≤s.re):
    MonotoneOn (mixedEnergyFlux 3 s Y P A Q) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro u U;exact (ext_mixed_energyD K0 charge B U).continuousAt.continuousWithinAt
  · intro u U;exact (ext_mixed_energyD K0 charge B (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(ext_mixed_energyD K0 charge B U).deriv]
    exact mul_nonneg S (mixedEnergy_nonneg (ext_f_pos ⟨U.1.le,U.2⟩) K0)

lemma ext_mixed_uv_shear_ratio {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (B:MixedEF 3 K m s Y DY A DA) (src:Y 0=0):
    Tendsto (quotient Y) (𝓝[>](0:ℝ)) (𝓝 (DY 0)):=by
  have H:HasDerivWithinAt Y (DY 0) (Ici 0) 0:=Polar.ComponentCompat.boundary_derivative
    (B.fieldC.mono Ico_subset_Icc_self) (B.shearC.mono Ico_subset_Icc_self)
    (fun u U=>(B.equation u U).choose_spec.choose_spec.1)
  have e:Tendsto (slope Y 0) (𝓝[>](0:ℝ)) (𝓝 (DY 0)):=
    (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp (H.mono Ioi_subset_Ici_self)
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  simp [slope,quotient,src,Complex.real_smul]

theorem ext_mixed_uv_energy {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (B:MixedEF 3 K m s Y DY A DA) (ys:Y 0=0) (as:A 0=1):
    Tendsto (mixedEnergyFlux 3 s (fieldSch 3 s Y) (momSch 3 s Y DY)
      (fieldSch 3 s A) (momSch 3 s A DA)) (𝓝[>](0:ℝ)) (𝓝 (dot s (canonical s A DA))):=by
  have E:=ext_phase_boundary s
  have y:=end_left B.fieldC
  rw [ys] at y
  have FY:Tendsto (fieldSch 3 s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase 3 s x*Y x) _ _
    simpa only [mul_zero] using E.mul y
  have FA:Tendsto (fieldSch 3 s A) (𝓝[>](0:ℝ)) (𝓝 1):=by
    change Tendsto (fun x=>phase 3 s x*A x) _ _
    simpa only [one_mul,as] using E.mul (end_left B.photonC)
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have S:=E.mul ((boundary_preMomentum (a:=3) (s:=s) B.fieldC B.shearC ys).sub
    (F.mul (ext_mixed_uv_shear_ratio B ys)))
  have PY:Tendsto (fun u=>momSch 3 s Y DY u-(d 3 u:ℂ)*fieldSch 3 s Y u) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,one_mul,sub_self,mul_zero] using S
  have PA:=ext_boundary_mom_limit (s:=s) B.photonC B.electricC
  have H:Tendsto (fun u=>dot (s*fieldSch 3 s Y u) (momSch 3 s Y DY u-(d 3 u:ℂ)*fieldSch 3 s Y u))
      (𝓝[>](0:ℝ)) (𝓝 0):=by simpa [dot] using dot_limit (FY.const_mul s) PY
  have Q:=dot_limit (FA.const_mul s) PA
  simp only [mul_one] at Q
  change Tendsto (fun u=>dot (s*fieldSch 3 s Y u) (momSch 3 s Y DY u-(d 3 u:ℂ)*fieldSch 3 s Y u)+
    dot (s*fieldSch 3 s A u) (momSch 3 s A DA u)) _ _
  simpa only [zero_add] using H.add Q

theorem ext_mixed_tip_energy {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hs:0<s.re) (B:MixedEF 3 K m s Y DY A DA):
    Tendsto (mixedEnergyFlux 3 s (fieldSch 3 s Y) (momSch 3 s Y DY)
      (fieldSch 3 s A) (momSch 3 s A DA)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=ext_phase_decay hs
  have FY:Tendsto (fieldSch 3 s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase 3 s x*Y x) _ _
    simpa only [zero_mul] using E.mul (end_right B.fieldC)
  have FA:Tendsto (fieldSch 3 s A) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase 3 s x*A x) _ _
    simpa only [zero_mul] using E.mul (end_right B.photonC)
  have PY:Tendsto (fun u=>momSch 3 s Y DY u-(d 3 u:ℂ)*fieldSch 3 s Y u) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,zero_mul] using E.mul (shift_tip (a:=3) (s:=s) B.fieldC B.shearC)
  have PA:Tendsto (momSch 3 s A DA) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase 3 s x*preMomentum 3 s A DA x) _ _
    simpa only [zero_mul] using E.mul (tip_preMomentum (a:=3) (s:=s) B.photonC B.electricC)
  have H:=dot_limit (FY.const_mul s) PY
  have Q:=dot_limit (FA.const_mul s) PA
  change Tendsto (fun u=>dot (s*fieldSch 3 s Y u) (momSch 3 s Y DY u-(d 3 u:ℂ)*fieldSch 3 s Y u)+
    dot (s*fieldSch 3 s A u) (momSch 3 s A DA u)) _ _
  simpa [dot] using H.add Q

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
