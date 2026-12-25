import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEJLWave
import AdS4CFT3.HydroElectricRNFiniteKPolarActualQuadratureInput
/-!
# Actual extremal quadrature reconstruction input

The exact previously established original physical component
quadrature system uses the open exterior true Schwarzschild
invariants and their derivatives. Its denominator is strictly
positive at a=3 with K>0; the extremal singularity belongs only
to the coordinate horizon and never to an interior integral.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat
def extremeQuadInput (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Input:=
  ⟨3,F.q,F.w s,f 3,invariantDen 3 F.K,invariantDenD 3,
    fun u=>fieldSch 3 s ψ u/(F.K:ℂ),
    fun u=>slopeSch 3 s ψ ψd u/(F.K:ℂ),
    fun u=>fieldSch 3 s v u/(F.K:ℂ),
    fun u=>slopeSch 3 s v vd u/(F.K:ℂ)⟩

lemma extremeQuad_K (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (extremeQuadInput F s ψ ψd v vd).K=F.K:=by
  unfold extremeQuadInput Input.K ExtremePhysicalFamily.K
  rw [mul_pow,F.μsq]

lemma extreme_frequency_square (F:ExtremePhysicalFamily) (s:ℂ):
    s^2= -(3:ℂ)*(F.w s)^2:=by
  calc
    s^2=(-I*(F.μ:ℂ)*F.w s)^2:=congrArg (fun z:ℂ=>z^2) (F.frequency s).symm
    _=-(3:ℂ)*(F.w s)^2:=by
      have h:(F.μ:ℂ)^2=3:=by exact_mod_cast F.μsq
      linear_combination (norm:=ring) (F.μ:ℂ)^2*(F.w s)^2*I_sq-h*(F.w s)^2

lemma extreme_field_cont {s:ℂ} {Y:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)):ContinuousOn (fieldSch 3 s Y) (Ico 0 1):=by
  have P:ContinuousOn (phase 3 s) (Ico 0 1):=fun u U=>(ext_phaseD U s).continuousAt.continuousWithinAt
  exact P.mul (C.mono Ico_subset_Icc_self)

lemma extreme_slope_cont {s:ℂ} {Y D:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)) (DC:ContinuousOn D (Icc 0 1)):
    ContinuousOn (slopeSch 3 s Y D) (Ico 0 1):=by
  have P:ContinuousOn (phase 3 s) (Ico 0 1):=fun u U=>(ext_phaseD U s).continuousAt.continuousWithinAt
  have G0:ContinuousOn (f 3) (Ico 0 1):=fun u U=>(fp_is_deriv 3 u).continuousAt.continuousWithinAt
  have G:ContinuousOn (fun u=>((f 3 u)⁻¹:ℝ)) (Ico 0 1):=
    G0.inv₀
      (fun u U=>(ext_f_pos U).ne')
  unfold slopeSch
  exact P.mul ((DC.mono Ico_subset_Icc_self).sub
    ((Complex.continuous_ofReal.comp_continuousOn G).const_mul s |>.mul (C.mono Ico_subset_Icc_self)))

lemma extreme_schwarz_slope_second {s:ℂ} {Y D:ℝ→ℂ} {u:ℝ}
    (U:u∈Ioo 0 1) {Z:ℂ} (D₁:HasDerivAt (momSch 3 s Y D) Z u):
    HasDerivAt (slopeSch 3 s Y D)
      ((Z-(fp 3 u:ℂ)*slopeSch 3 s Y D u)/(f 3 u:ℂ)) u:=by
  have F:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have E:slopeSch 3 s Y D=ᶠ[𝓝 u] fun x=>momSch 3 s Y D x/(f 3 x:ℂ):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (eq_div_iff (ofReal_ne_zero.mpr (ext_f_pos ⟨X.1.le,X.2⟩).ne')).mpr
      (by rw [sch_mom_eq (ext_f_pos ⟨X.1.le,X.2⟩).ne'];ring)
  apply ((D₁.fun_div (fp_is_deriv 3 u).ofReal_comp F).congr_of_eventuallyEq E).congr_deriv
  rw [sch_mom_eq (ext_f_pos ⟨U.1.le,U.2⟩).ne']
  field_simp [F] <;> ring

lemma extreme_quad_background_coeffs (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):
    let A:=extremeQuadInput F s ψ ψd v vd
    (A.b u).fp=(fp 3 u:ℂ) ∧ (A.b u).Hd=(invariantDenD 3 u:ℂ) ∧
      (A.b u).α=(invariantAlpha 3 F.K u:ℝ) ∧ (A.b u).β=(invariantBeta 3 F.K u:ℝ):=
  extreme_background_coeffs F s ψ ψd v vd U

theorem extreme_quad_input_ok (F:ExtremePhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd):
    InputOK (extremeQuadInput F s ψ ψd v vd):=by
  let A:=extremeQuadInput F s ψ ψd v vd
  have wave:=ext_coupled_schwarz_physical F.Kpos L
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have hfp:Continuous (f 3):=continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv 3 u).continuousAt)
  have hH:Continuous (invariantDen 3 F.K):=by unfold invariantDen;fun_prop
  have hdH:Continuous (invariantDenD 3):=by unfold invariantDenD;fun_prop
  have k:A.K=F.K:=extremeQuad_K F s ψ ψd v vd
  refine ⟨by norm_num [extremeQuadInput],F.q0,?_,?_,hfp.continuousOn,hH.continuousOn,hdH.continuousOn,
    (extreme_field_cont L.psiC).div_const _,
    (extreme_slope_cont L.psiC L.psiSlopeC).div_const _,
    (extreme_field_cont L.vC).div_const _,
    (extreme_slope_cont L.vC L.vSlopeC).div_const _,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun u U=>ext_f_pos U
  · exact fun u U=>extreme_invariant_den_positive F.Kpos ⟨U.1,U.2.le⟩
  · intro u U
    change HasDerivAt (f 3) (u*(A.K-invariantDen 3 F.K u)) u
    rw [k]
    apply (fp_is_deriv 3 u).congr_deriv
    linear_combination (invariantDen_background 3 F.K u).1
  · intro u U;exact invariantDen_deriv 3 F.K u
  · intro u U
    change invariantDen 3 F.K u-u*invariantDenD 3 u=A.K+4*3*u^2
    rw [k]
    exact (invariantDen_background 3 F.K u).2
  · exact fun u U=>(wave.psiDeriv u U).div_const _
  · intro u U
    have C:=extreme_quad_background_coeffs F s ψ ψd v vd U
    have B:=extreme_ejl_couplings F.Kpos U
    have p:=wave.psiEquation u U
    have H:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have V:=ejlV_exact U.1.ne' (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    have W:=ejlC4_exact U.1.ne' (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [V,W] at p
    apply ((extreme_schwarz_slope_second U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.1,C.2.2.1,C.2.2.2]
    simp only [extremeQuadInput,Input.b]
    rw [extreme_frequency_square F s]
    unfold invariantDenD
    push_cast
    ring
  · exact fun u U=>(wave.electricDeriv u U).div_const _
  · intro u U
    have C:=extreme_quad_background_coeffs F s ψ ψd v vd U
    have p:=wave.electricEquation u U
    have H0:invariantDen 3 F.K u≠0:=(extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [ejlC2_exact U.1.ne' H0] at p
    apply ((extreme_schwarz_slope_second U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.2.1,C.2.2.2]
    simp only [extremeQuadInput,Input.b]
    rw [extreme_frequency_square F s]
    push_cast
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
