import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureSlopes
import AdS4CFT3.HydroElectricRNFiniteKPolarActualLocalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarComponentCompatibility
/-!
# True retarded RN invariants supply the global quadrature input

The previously constructed actual regular ingoing polar pair
is converted with its true optical phase to the EJL physical
Schwarzschild invariants. We prove their exact slope and
second derivative equations (including the derivative coupling)
and their continuous traces on [0,1). The four-quadrature
reconstruction thus uses the actual causal bulk solution,
not a freely prescribed C¹ forcing profile.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def physicalQuadInput (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Input:=
  ⟨F.a,F.q,F.w s,f F.a,invariantDen F.a F.K,invariantDenD F.a,
    fun u=>fieldSch F.a s ψ u/(F.K:ℂ),
    fun u=>slopeSch F.a s ψ ψd u/(F.K:ℂ),
    fun u=>fieldSch F.a s v u/(F.K:ℂ),
    fun u=>slopeSch F.a s v vd u/(F.K:ℂ)⟩

lemma physicalQuad_K (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (physicalQuadInput F s ψ ψd v vd).K=F.K:=by
  unfold physicalQuadInput Input.K PhysicalFamily.K PhysicalFamily.a
  simp only
  ring

lemma physical_frequency_square (F:PhysicalFamily) (s:ℂ):
    s^2= -(F.a:ℂ)*(F.w s)^2:=by
  calc
    s^2=(-I*(F.μ:ℂ)*F.w s)^2:=congrArg (fun z:ℂ=>z^2) (F.frequency s).symm
    _=-(F.a:ℂ)*(F.w s)^2:=by
      unfold PhysicalFamily.a
      push_cast
      linear_combination (norm:=ring) (F.μ:ℂ)^2*(F.w s)^2*I_sq

lemma physical_field_cont {a:ℝ} {s:ℂ} {Y:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Icc 0 1)):ContinuousOn (fieldSch a s Y) (Ico 0 1):=by
  have P:ContinuousOn (phase a s) (Ico 0 1):=fun u U=>(phaseD ha hot U s).continuousAt.continuousWithinAt
  exact P.mul (C.mono Ico_subset_Icc_self)

lemma physical_slope_cont {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Icc 0 1)) (DC:ContinuousOn D (Icc 0 1)):
    ContinuousOn (slopeSch a s Y D) (Ico 0 1):=by
  have P:ContinuousOn (phase a s) (Ico 0 1):=fun u U=>(phaseD ha hot U s).continuousAt.continuousWithinAt
  have G0:ContinuousOn (f a) (Ico 0 1):=fun u U=>(fp_is_deriv a u).continuousAt.continuousWithinAt
  have G:ContinuousOn (fun u=>((f a u)⁻¹:ℝ)) (Ico 0 1):=
    G0.inv₀
      (fun u U=>(exterior_positive ha hot U).ne')
  unfold slopeSch
  exact P.mul ((DC.mono Ico_subset_Icc_self).sub
    ((Complex.continuous_ofReal.comp_continuousOn G).const_mul s |>.mul (C.mono Ico_subset_Icc_self)))

lemma schwarz_slope_second {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} {u:ℝ} (ha:0≤a) (hot:a<3)
    (U:u∈Ioo 0 1) {Z:ℂ} (D₁:HasDerivAt (momSch a s Y D) Z u):
    HasDerivAt (slopeSch a s Y D)
      ((Z-(fp a u:ℂ)*slopeSch a s Y D u)/(f a u:ℂ)) u:=by
  have F:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have E:slopeSch a s Y D=ᶠ[𝓝 u] fun x=>momSch a s Y D x/(f a x:ℂ):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (eq_div_iff (ofReal_ne_zero.mpr (exterior_positive ha hot ⟨X.1.le,X.2⟩).ne')).mpr
      (by rw [sch_mom_eq (exterior_positive ha hot ⟨X.1.le,X.2⟩).ne'];ring)
  apply ((D₁.fun_div (fp_is_deriv a u).ofReal_comp F).congr_of_eventuallyEq E).congr_deriv
  rw [sch_mom_eq (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne']
  field_simp [F] <;> ring

lemma quad_background_coeffs (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):
    let A:=physicalQuadInput F s ψ ψd v vd
    (A.b u).fp=(fp F.a u:ℂ) ∧
    (A.b u).Hd=(invariantDenD F.a u:ℂ) ∧
    (A.b u).α=(invariantAlpha F.a F.K u:ℝ) ∧
    (A.b u).β=(invariantBeta F.a F.K u:ℝ):=by
  have E:=invariantDen_background F.a F.K u
  have H0:invariantDen F.a F.K u≠0:=(invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩).ne'
  have qK:(F.a:ℂ)*(F.q:ℂ)^2=(F.K:ℂ):=F.K_eq.symm
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have L:(fp F.a u:ℂ)+(u:ℂ)*(invariantDen F.a F.K u:ℂ)=(F.K:ℂ)*(u:ℂ):=by exact_mod_cast E.1
  have M:(invariantDen F.a F.K u:ℂ)-(u:ℂ)*(invariantDenD F.a u:ℂ)=
      (F.K:ℂ)+4*(F.a:ℂ)*(u:ℂ)^2:=by exact_mod_cast E.2
  dsimp [physicalQuadInput,Input.b,Background.fp,Background.Hd,Background.α,Background.β,Background.K]
  rw [qK]
  have Fp:(u:ℂ)*((F.K:ℂ)-(invariantDen F.a F.K u:ℂ))=(fp F.a u:ℂ):=by linear_combination -L
  have Hd:((invariantDen F.a F.K u:ℂ)-(F.K:ℂ))/(u:ℂ)-4*(F.a:ℂ)*(u:ℂ)=
      (invariantDenD F.a u:ℂ):=by
    field_simp [x0]
    linear_combination (norm:=ring) M
  refine ⟨Fp,Hd,?_,?_⟩
  · unfold invariantAlpha
    push_cast
    ring
  · rw [Fp,Hd]
    unfold invariantBeta invariantDenD
    push_cast
    ring

theorem actual_quad_input_ok (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    InputOK (physicalQuadInput F s ψ ψd v vd):=by
  let A:=physicalQuadInput F s ψ ψd v vd
  have wave:=coupled_schwarz_physical F.apos.le F.hot F.Kpos L
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have hfp:Continuous (f F.a):=continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv F.a u).continuousAt)
  have hH:Continuous (invariantDen F.a F.K):=by unfold invariantDen;fun_prop
  have hdH:Continuous (invariantDenD F.a):=by unfold invariantDenD;fun_prop
  have k:A.K=F.K:=physicalQuad_K F s ψ ψd v vd
  refine ⟨F.apos,F.q0,?_,?_,hfp.continuousOn,hH.continuousOn,hdH.continuousOn,
    (physical_field_cont F.apos.le F.hot L.psiC).div_const _,
    (physical_slope_cont F.apos.le F.hot L.psiC L.psiSlopeC).div_const _,
    (physical_field_cont F.apos.le F.hot L.vC).div_const _,
    (physical_slope_cont F.apos.le F.hot L.vC L.vSlopeC).div_const _,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun u U=>exterior_positive F.apos.le F.hot U
  · exact fun u U=>invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1,U.2.le⟩
  · intro u U
    change HasDerivAt (f F.a) (u*(A.K-invariantDen F.a F.K u)) u
    rw [k]
    apply (fp_is_deriv F.a u).congr_deriv
    linear_combination (invariantDen_background F.a F.K u).1
  · intro u U;exact invariantDen_deriv F.a F.K u
  · intro u U
    change invariantDen F.a F.K u-u*invariantDenD F.a u=A.K+4*F.a*u^2
    rw [k]
    exact (invariantDen_background F.a F.K u).2
  · exact fun u U=>(wave.psiDeriv u U).div_const _
  · intro u U
    have C:=quad_background_coeffs F s ψ ψd v vd U
    have B:=actual_ejl_couplings F.apos.le F.hot F.Kpos U
    have p:=wave.psiEquation u U
    have H:(f F.a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive F.apos.le F.hot ⟨U.1.le,U.2⟩).ne'
    have V:=ejlV_exact U.1.ne' (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    have W:=ejlC4_exact U.1.ne' (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [V,W] at p
    apply ((schwarz_slope_second F.apos.le F.hot U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.1,C.2.2.1,C.2.2.2]
    simp only [physicalQuadInput,Input.b]
    rw [physical_frequency_square F s]
    unfold invariantDenD
    push_cast
    ring
  · exact fun u U=>(wave.electricDeriv u U).div_const _
  · intro u U
    have C:=quad_background_coeffs F s ψ ψd v vd U
    have p:=wave.electricEquation u U
    have H0:invariantDen F.a F.K u≠0:=(invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [ejlC2_exact U.1.ne' H0] at p
    apply ((schwarz_slope_second F.apos.le F.hot U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.2.1,C.2.2.2]
    simp only [physicalQuadInput,Input.b]
    rw [physical_frequency_square F s]
    push_cast
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
