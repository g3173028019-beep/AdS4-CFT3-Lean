import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticSchwarz
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalOriginalComponents
/-!
# Actual static extremal original source component solution

The physical static branch need not have an ordinary finite
tip derivative. Nevertheless its original Schwarzschild
invariants and all six independent boundary values are
well-defined on [0,1); the actual four quadratures give the
ten original scaled Einstein-Maxwell component equations.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

theorem static_quad_input_ok (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd):
    InputOK (extremeQuadInput F 0 ψ ψd v vd):=by
  let A:=extremeQuadInput F 0 ψ ψd v vd
  have wave:=static_coupled_schwarz_physical F.Kpos L
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have hfp:Continuous (f 3):=continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv 3 u).continuousAt)
  have hH:Continuous (invariantDen 3 F.K):=by unfold invariantDen;fun_prop
  have hdH:Continuous (invariantDenD 3):=by unfold invariantDenD;fun_prop
  have k:A.K=F.K:=extremeQuad_K F 0 ψ ψd v vd
  have py:ContinuousOn (fieldSch 3 0 ψ) (Ico 0 1):=by rw [static_field_eq];exact L.psiC
  have pd:ContinuousOn (slopeSch 3 0 ψ ψd) (Ico 0 1):=by rw [static_slope_eq];exact L.psiSlopeC
  have vy:ContinuousOn (fieldSch 3 0 v) (Ico 0 1):=by rw [static_field_eq];exact L.vC
  have vdC:ContinuousOn (slopeSch 3 0 v vd) (Ico 0 1):=by rw [static_slope_eq];exact L.vSlopeC
  refine ⟨by norm_num [extremeQuadInput],F.q0,?_,?_,hfp.continuousOn,hH.continuousOn,hdH.continuousOn,
    py.div_const _,
    pd.div_const _,
    vy.div_const _,
    vdC.div_const _,?_,?_,?_,?_,?_,?_,?_⟩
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
    have C:=extreme_quad_background_coeffs F 0 ψ ψd v vd U
    have B:=extreme_ejl_couplings F.Kpos U
    have p:=wave.psiEquation u U
    have H:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have V:=ejlV_exact U.1.ne' (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    have W:=ejlC4_exact U.1.ne' (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [V,W] at p
    apply ((extreme_schwarz_slope_second U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.1,C.2.2.1,C.2.2.2]
    simp only [extremeQuadInput,Input.b]
    rw [extreme_frequency_square F 0]
    unfold invariantDenD
    push_cast
    ring
  · exact fun u U=>(wave.electricDeriv u U).div_const _
  · intro u U
    have C:=extreme_quad_background_coeffs F 0 ψ ψd v vd U
    have p:=wave.electricEquation u U
    have H0:invariantDen 3 F.K u≠0:=(extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
    rw [ejlC2_exact U.1.ne' H0] at p
    apply ((extreme_schwarz_slope_second U p).div_const (F.K:ℂ)).congr_deriv
    rw [C.1,C.2.2.1,C.2.2.2]
    simp only [extremeQuadInput,Input.b]
    rw [extreme_frequency_square F 0]
    push_cast
    ring

lemma static_quad_boundary_rows (F:ExtremePhysicalFamily) {s:ℂ}
    (M:MetricSources) (E:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV 3 F.K F.μ s (F.h s M) (F.z s E) M (F.normalFromPair s M E ψ v) ψ ψd v vd):
    BoundaryRows (extremeQuadInput F s ψ ψd v vd)
      (originalBoundaryMetric M) (extremeBoundaryGauge F E):=by
  let A:=extremeQuadInput F s ψ ψd v vd
  have k:A.K=F.K:=extremeQuad_K F s ψ ψd v vd
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have f0:f 3 0=1:=by simp [f]
  have phase0:phase 3 s 0=1:=by simp [phase,depth]
  have H0:invariantDen 3 F.K 0=F.K:=by simp [invariantDen]
  have L0:invariantDenD 3 0=c0 3:=by simp [invariantDenD]
  refine ⟨f0,?_,?_,?_⟩
  · change invariantDen 3 F.K 0=A.K
    rw [k,H0]
  · change slopeSch 3 s ψ ψd 0/(F.K:ℂ)+(invariantDenD 3 0:ℂ)/(A.K:ℂ)*
      (fieldSch 3 s ψ 0/(F.K:ℂ))+4/(A.K:ℂ)*(fieldSch 3 s v 0/(F.K:ℂ))=
        -boundaryInvariantMetric A (originalBoundaryMetric M)/2
    rw [k,L0]
    unfold fieldSch slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have h:boundaryInvariantMetric A (originalBoundaryMetric M)=F.h s M:=by
      unfold boundaryInvariantMetric A originalBoundaryMetric extremeQuadInput ExtremePhysicalFamily.h invMetric
      dsimp only
      norm_num <;>ring
    rw [h]
    have e:=B.metricSource
    unfold c0
    push_cast
    field_simp [k0] at e ⊢
    norm_num at e ⊢
    linear_combination (norm:=ring) e
  · change slopeSch 3 s v vd 0/(F.K:ℂ)=
      -(3:ℂ)*(F.q:ℂ)*((F.q:ℂ)*((F.μ:ℂ)*E.atSource)+F.w s*((F.μ:ℂ)*E.axSource))
    unfold slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have e:=B.electricSource
    unfold ExtremePhysicalFamily.z invElectric at e
    field_simp [k0]
    linear_combination (norm:=ring) e


theorem ExtremePhysicalFamily.actual_static_original_components (F:ExtremePhysicalFamily)
    (M:MetricSources) (E:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ 0 (F.h 0 M) (F.z 0 E) M (F.normalFromPair 0 M E ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w 0) M E (F.normalFromPair 0 M E ψ v) ∧
      let A:=extremeQuadInput F 0 ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F E)
      let p:=quadProfile A z
      FullScaledComponentSolution p (Ioo (0:ℝ) 1) ∧
      p.S 0=M.xx+M.yy ∧ p.Y 0=M.yy ∧ p.T 0=M.tt ∧ p.X 0=M.tx ∧
      p.t 0=(F.μ:ℂ)*E.atSource ∧ p.l 0=(F.μ:ℂ)*E.axSource:=by
  obtain ⟨ψ,ψd,v,vd,L,B,W,_,_⟩:=F.actual_static_coupled M E
  have O:=static_quad_input_ok F L
  have U:=static_quad_boundary_rows F M E B
  have G:=quadrature_full_original_equations O (boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F E))
  obtain ⟨pS,pY,pT,pX,pt,pl⟩:=full_component_boundary O U
  exact ⟨ψ,ψd,v,vd,L,B,W,G,pS,pY,pT,pX,pt,pl⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
