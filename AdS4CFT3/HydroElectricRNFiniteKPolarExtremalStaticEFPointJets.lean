import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticInvariantHigher
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFSecondReadout
import AdS4CFT3.HydroElectricRNFiniteKPolarEFExteriorJetPack
/-!
# Actual static longitudinal EF point jets and residual equations

The true static coupled exterior fields have the exact
same local physical EF invariant readouts as the dynamic
field, but their selected horizon class is different.
Using the actual static invariant higher derivatives
supplies the local fields, first/second jet algebra and
both differentiated invariant equation residuals. No
artificial continuous ordinary horizon derivative is
imposed when the small IR exponent lies below unity.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma static_ef_point_jets (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMaxwellPointJets (extremeEFInput F 0 ψ ψd v vd) u (extremeVdd F 0 ψ ψd v vd u):=by
  let A:=extremeEFInput F 0 ψ ψd v vd
  have R:=actual_static_invariant_higher_on F.Kpos L
  obtain ⟨_,_,P,_,V,_,_,_⟩:=L.pairEquation u U
  obtain ⟨fD,HD,_,_⟩:=extreme_background_coeffs F 0 ψ ψd v vd U
  have fD':(A.b u).fp=(fp 3 u:ℂ):=fD
  have HD':(A.b u).Hd=(invariantDenD 3 u:ℂ):=HD
  refine ⟨by norm_num [extremeEFInput],ofReal_ne_zero.mpr F.q0,
    ofReal_ne_zero.mpr (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne',
    ?_,?_,?_,P.div_const _,(R.phiSecond u U).div_const _,V.div_const _,(R.vSecond u U).div_const _⟩
  · rw [fD'];exact (fp_is_deriv 3 u).ofReal_comp
  · rw [HD'];exact (invariantDen_deriv 3 F.K u).ofReal_comp
  · have D:HasDerivAt (fun x:ℝ=>(invariantDenD 3 x:ℂ)) (-8*(3:ℂ)) u:=by
      unfold invariantDenD
      push_cast
      apply ((hasDerivAt_const u (c0 3:ℂ)).fun_sub
        (Complex.ofRealCLM.hasDerivAt.const_mul (8*(3:ℂ)))).congr_deriv
      simp
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (extreme_background_coeffs F 0 ψ ψd v vd X).2.1

lemma static_ef_residuals (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F 0 ψ ψd v vd
    efPResidual (A.b u) A.k (A.j u)=0∧
    efVResidual (A.b u) A.k (A.j u) (extremeVdd F 0 ψ ψd v vd u)=0:=by
  let A:=extremeEFInput F 0 ψ ψd v vd
  let b:=A.b u
  have R:=actual_static_invariant_higher_on F.Kpos L
  obtain ⟨p2,v2,_,pD,_,vD,P,V⟩:=L.pairEquation u U
  have pE:invariantPhiSecond 3 F.K 0 ψ ψd v vd u=p2:=(R.phiSecond u U).unique pD
  have vE:invariantVSecond 3 F.K 0 ψ ψd v vd u=v2:=(R.vSecond u U).unique vD
  obtain ⟨C₁,C₂,C₃,C₄⟩:=extreme_coupled_coefficients F.Kpos ⟨U.1.le,U.2.le⟩
  rw [C₁,C₂] at P
  rw [C₃,C₄] at V
  obtain ⟨Fp,Hd,α,β⟩:=extreme_background_coeffs F 0 ψ ψd v vd U
  have Fp':b.fp=(fp 3 u:ℂ):=Fp
  have Hd':b.Hd=(invariantDenD 3 u:ℂ):=Hd
  have α':b.α=(invariantAlpha 3 F.K u:ℝ):=α
  have β':b.β=(invariantBeta 3 F.K u:ℝ):=β
  have f':b.f=(f 3 u:ℂ):=rfl
  have H':b.H=(invariantDen 3 F.K u:ℂ):=rfl
  have a':b.a=(3:ℂ):=rfl
  have s':efFrequency b A.k=0:=extreme_ef_s F 0 ψ ψd v vd
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  change efPResidual b A.k (A.j u)=0∧efVResidual b A.k (A.j u) (extremeVdd F 0 ψ ψd v vd u)=0
  constructor
  · unfold efPResidual
    rw [Fp',Hd',α',β',f',s']
    change (f 3 u:ℂ)*(invariantPhiSecond 3 F.K 0 ψ ψd v vd u/(F.K:ℂ))+
      ((fp 3 u:ℂ)-2*(0:ℂ))*(ψd u/(F.K:ℂ))-
      ((invariantAlpha 3 F.K u:ℂ)+(invariantDenD 3 u:ℂ)*(invariantBeta 3 F.K u:ℂ))*
        (ψ u/(F.K:ℂ))-4*(invariantBeta 3 F.K u:ℂ)*(v u/(F.K:ℂ))=0
    rw [pE]
    unfold invariantDenD
    push_cast at P ⊢
    field_simp [K0]
    linear_combination (norm:=ring) P
  · unfold efVResidual
    rw [Fp',α',β',f',s',H',a']
    change (f 3 u:ℂ)*(invariantVSecond 3 F.K 0 ψ ψd v vd u/(F.K:ℂ))+
      ((fp 3 u:ℂ)-2*(0:ℂ))*(vd u/(F.K:ℂ))-(invariantAlpha 3 F.K u:ℂ)*(v u/(F.K:ℂ))-
      (3:ℂ)*((invariantDen 3 F.K u:ℂ)*(invariantBeta 3 F.K u:ℂ)+(fp 3 u:ℂ)-2*(0:ℂ))*
        (ψ u/(F.K:ℂ))-2*(3:ℂ)*(f 3 u:ℂ)*(ψd u/(F.K:ℂ))=0
    rw [vE]
    push_cast at V ⊢
    field_simp [K0]
    linear_combination (norm:=ring) V

lemma static_ef_metric_jets (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMetricPointJets (extremeEFInput F 0 ψ ψd v vd) u
      (extremePhiThird F 0 ψ ψd v vd u) (extremeVdd F 0 ψ ψd v vd u):=by
  have J:=static_ef_point_jets F L U
  have R:=actual_static_invariant_higher_on F.Kpos L
  exact ⟨J,ef_input_fp_derivative J U.1.ne',(R.phiThird u U).div_const _⟩

lemma static_ef_residuals_deriv (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F 0 ψ ψd v vd
    efPResidualD (A.b u) A.k (A.j u) (extremePhiThird F 0 ψ ψd v vd u)=0∧
    efVResidualD (A.b u) A.k (A.j u) (extremeVdd F 0 ψ ψd v vd u)
      (extremeVThird F 0 ψ ψd v vd u)=0:=by
  let A:=extremeEFInput F 0 ψ ψd v vd
  have J:=static_ef_metric_jets F L U
  have R:=actual_static_invariant_higher_on F.Kpos L
  have VD:HasDerivAt (extremeVdd F 0 ψ ψd v vd) (extremeVThird F 0 ψ ψd v vd u) u:=
    (R.vThird u U).div_const _
  have P:=efPResidual_deriv J
  have V:=efVResidual_deriv J VD
  have P0:HasDerivAt (fun x=>efPResidual (A.b x) A.k (A.j x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (static_ef_residuals F L X).1
  have V0:HasDerivAt (fun x=>efVResidual (A.b x) A.k (A.j x) (extremeVdd F 0 ψ ψd v vd x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (static_ef_residuals F L X).2
  exact ⟨P.unique P0,V.unique V0⟩

def staticEFExteriorReadout (F:ExtremePhysicalFamily) (ψ ψd v vd:ℝ→ℂ):EFExteriorReadoutJets:=
  ⟨extremeEFSecondReadout F 0 ψ ψd v vd,
    fun u=>invariantPhiFourth 3 F.K 0 ψ ψd v vd u/(F.K:ℂ)⟩

lemma static_ef_exterior_valid (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    (staticEFExteriorReadout F ψ ψd v vd).ValidAt u:=by
  let J:=extremeEFSecondReadout F 0 ψ ψd v vd
  let A:=J.A
  have eA:A=extremeEFInput F 0 ψ ψd v vd:=rfl
  have K:=static_ef_metric_jets F L U
  have R:=actual_static_invariant_higher_on F.Kpos L
  have e:A.K=(F.K:ℂ):=extreme_ef_k F 0 ψ ψd v vd
  have K0:A.K≠0:=e ▸ ofReal_ne_zero.mpr F.Kpos.ne'
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have fppD:HasDerivAt (fun y=>(A.b y).fpp) (backgroundFppD (A.b u)) u:=by
    have d:=(((hasDerivAt_const u A.K).fun_sub K.HD).const_mul (2:ℂ)).fun_add
      ((x.pow 2).const_mul (4*A.a))
    apply d.congr_deriv
    unfold backgroundFppD
    simp [eA,EFReadoutInput.b] <;>ring
  have HddD:HasDerivAt (fun y=>(A.b y).Hdd) 0 u:=by
    change HasDerivAt (fun _:ℝ=> -8*A.a) 0 u
    exact hasDerivAt_const u _
  have J0:J.ValidAt u:=⟨K.H0,K0,K.q0,⟨K.fD,K.fpD⟩,⟨K.fpD,fppD⟩,⟨K.HD,K.HdD⟩,⟨K.HdD,HddD⟩,
    ⟨K.phiD,K.phidD⟩,⟨K.phidD,K.phiddD⟩,⟨K.vD,K.vdD⟩,⟨K.vdD,(R.vThird u U).div_const _⟩⟩
  exact ⟨J0,⟨(R.phiThird u U).div_const _,(R.phiFourth u U).div_const _⟩,K.a0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
