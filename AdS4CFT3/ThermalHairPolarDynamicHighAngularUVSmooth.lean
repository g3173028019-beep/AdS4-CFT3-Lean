import AdS4CFT3.ThermalHairPolarDynamicHighAngularUVCoordinates

/-!
# Differentiability of the exact regular angular UV potential

All denominators of the rescaled rational chart are nonzero
at the joint AdS boundary/zero-inverse-angle point. This
verifies C¹ control in all background and angular directions
including the tangential Robin cutoff.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

theorem angular_UV_smooth (g:ℝ) (gp:0<g):
    ContDiffAt ℝ 1 (angularScalarRemainder g) angularUVOrigin ∧
      ContDiffAt ℝ 1 (angularMixed g) angularUVOrigin ∧
      ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>mixedFaceP (uvBackground g x) (uvAngle x) (uvTheta x)) angularUVOrigin ∧
      ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>mixedFaceQ (uvBackground g x) (uvAngle x)) angularUVOrigin:=by
  let O:=angularUVOrigin
  let B:=uvBackground g
  let n:=uvAngle
  let th:=uvTheta
  have X:ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1) O:=
    contDiffAt_fst.comp O contDiffAt_fst
  have D:ContDiffAt ℝ 1 (fun x=>(B x).d) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 0) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 0) O.1.1 by fun_prop).comp O X
  have F:ContDiffAt ℝ 1 (fun x=>(B x).F) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 1) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 1) O.1.1 by fun_prop).comp O X
  have E':ContDiffAt ℝ 1 (fun x=>(B x).e) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 2) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 2) O.1.1 by fun_prop).comp O X
  have P:ContDiffAt ℝ 1 (fun x=>(B x).P) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 3) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 3) O.1.1 by fun_prop).comp O X
  have Q:ContDiffAt ℝ 1 (fun x=>(B x).Q) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 4) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 4) O.1.1 by fun_prop).comp O X
  have R:ContDiffAt ℝ 1 (fun x=>(B x).rho) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 5) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 5) O.1.1 by fun_prop).comp O X
  have M:ContDiffAt ℝ 1 (fun x=>(B x).mass) O:=by
    change ContDiffAt ℝ 1 (fun x:AngularFaceCoordinates=>x.1.1 6) O
    exact (show ContDiffAt ℝ 1 (fun x:Coordinates=>x 6) O.1.1 by fun_prop).comp O X
  have G:ContDiffAt ℝ 1 (fun x=>(B x).g) O:=contDiffAt_const
  have N:ContDiffAt ℝ 1 n O:=contDiffAt_snd
  have Th:ContDiffAt ℝ 1 th O:=contDiffAt_snd.comp O contDiffAt_fst
  have U:ContDiffAt ℝ 1 (fun x=>-(th x)^2) O:=by fun_prop
  have d0:0<(B O).d:=by norm_num [B,O,angularUVOrigin,uvBackground,uvOrigin]
  have f0:0<(B O).F:=by norm_num [B,O,angularUVOrigin,uvBackground,uvOrigin]
  have g0:0<(B O).g:=gp
  have e0:0<ellBar (B O) (n O):=by simpa [n,O,uvAngle,angularUVOrigin,ellBar] using d0
  have t0:0<totalBar (B O) (n O):=by simpa [n,O,uvAngle,angularUVOrigin,totalBar,ellBar] using d0
  have a0:0<1+2*n O:=by norm_num [n,O,uvAngle,angularUVOrigin]
  have det0:0<detBar (B O) (n O):=by unfold detBar;positivity
  have e:ContDiffAt ℝ 1 (fun x=>ellBar (B x) (n x)) O:=by
    simp only [ellBar];fun_prop
  have t:ContDiffAt ℝ 1 (fun x=>totalBar (B x) (n x)) O:=by
    simp only [totalBar];fun_prop
  have hi:ContDiffAt ℝ 1 (fun x=>H (B x)) O:=by simp only [H];fun_prop
  have b:ContDiffAt ℝ 1 (fun x=>bForm (B x) (n x)) O:=by
    simp only [bForm];fun_prop (disch:=positivity)
  have d:ContDiffAt ℝ 1 (fun x=>dForm (B x) (n x)) O:=by
    simp only [dForm];fun_prop (disch:=positivity)
  have K:ContDiffAt ℝ 1 (fun x=>kForm (B x) (n x)) O:=by
    simp only [kForm];fun_prop (disch:=positivity)
  have det:ContDiffAt ℝ 1 (fun x=>detBar (B x) (n x)) O:=by
    simp only [detBar];fun_prop (disch:=positivity)
  have A:ContDiffAt ℝ 1 (fun x=>areaBar (B x) (n x)) O:=by
    simp only [areaBar];fun_prop (disch:=positivity)
  have P':ContDiffAt ℝ 1 (fun x=>normalBar (B x) (n x)) O:=by
    simp only [normalBar];fun_prop (disch:=positivity)
  have hc:ContDiffAt ℝ 1 (fun x=>hcBar (B x) (n x)) O:=by
    simp only [hcBar];fun_prop (disch:=positivity)
  have hv:ContDiffAt ℝ 1 (fun x=>hvBar (B x) (n x)) O:=by
    simp only [hvBar];fun_prop (disch:=positivity)
  have hp:ContDiffAt ℝ 1 (fun x=>hpBar (B x) (n x)) O:=by
    simp only [hpBar];fun_prop (disch:=positivity)
  have V:ContDiffAt ℝ 1 (fun x=>field (B x) (n x)) O:=by simp only [field];fun_prop
  have lapse:ContDiffAt ℝ 1 (fun x=>lapseBar (B x) (n x)) O:=by
    simp only [lapseBar];fun_prop
  have qf:ContDiffAt ℝ 1 (fun x=>qforce (data (B x) 0)) O:=by
    simp only [qforce,excess_exact]
    change ContDiffAt ℝ 1 (fun x=>(B x).P*(2*(B x).F+(B x).e*(B x).rho)-(B x).d*(B x).Q) O
    fun_prop
  have v:ContDiffAt ℝ 1 (fun x=>areaVelocity (B x) (n x)) O:=by
    simp only [areaVelocity];fun_prop (disch:=positivity)
  have nv:ContDiffAt ℝ 1 (fun x=>normalVelocityBar (B x) (n x)) O:=by
    simp only [normalVelocityBar];fun_prop
  have dd:ContDiffAt ℝ 1 (fun x=>dDot0 (B x)) O:=by
    change ContDiffAt ℝ 1 (fun x=>(B x).g*(B x).d*(B x).P^2*(B x).rho) O
    fun_prop
  have fd:ContDiffAt ℝ 1 (fun x=>fDot0 (B x)) O:=by
    simp only [fDot0,FDot,excess_exact]
    change ContDiffAt ℝ 1 (fun x=>(B x).rho*((B x).e-(B x).g*(B x).P^2*(B x).F)) O
    fun_prop
  have pd:ContDiffAt ℝ 1 (fun x=>pDot0 (B x)) O:=by
    simp only [pDot0,PDot,excess_exact]
    change ContDiffAt ℝ 1 (fun x=>(B x).d*(B x).Q/(B x).F-2*(B x).P-(B x).e*(B x).P*(B x).rho/(B x).F+(B x).g*(B x).P^3*(B x).rho) O
    fun_prop (disch:=positivity)
  have qd:ContDiffAt ℝ 1 (fun x=>qDot0 (B x)) O:=by
    change ContDiffAt ℝ 1 (fun x=>(B x).Q+(B x).mass*(B x).P) O
    fun_prop
  have rd:ContDiffAt ℝ 1 (fun x=>rhoDot0 (B x)) O:=by
    change ContDiffAt ℝ 1 (fun x=> -2*(B x).rho) O
    fun_prop
  have ed:ContDiffAt ℝ 1 (fun x=>eDot0 (B x)) O:=by simp only [eDot0];fun_prop
  have eld:ContDiffAt ℝ 1 (fun x=>ellDotBar (B x) (n x)) O:=by
    simp only [ellDotBar];fun_prop
  have td:ContDiffAt ℝ 1 (fun x=>totalDotBar (B x) (n x)) O:=by
    simp only [totalDotBar];fun_prop
  have load:ContDiffAt ℝ 1 (fun x=>dLoadBar (B x) (n x)) O:=by
    simp only [dLoadBar];fun_prop
  have loadd:ContDiffAt ℝ 1 (fun x=>dLoadDotBar (B x) (n x)) O:=by
    simp only [dLoadDotBar];fun_prop
  have kd:ContDiffAt ℝ 1 (fun x=>kDot (B x) (n x)) O:=by
    simp only [kDot];fun_prop (disch:=positivity)
  have dfd:ContDiffAt ℝ 1 (fun x=>dFormDot (B x) (n x)) O:=by
    simp only [dFormDot];fun_prop (disch:=positivity)
  have k1:ContDiffAt ℝ 1 (fun x=>k11 (B x) (n x)) O:=by
    simp only [k11];fun_prop (disch:=positivity)
  have k2:ContDiffAt ℝ 1 (fun x=>k12 (B x) (n x)) O:=by
    simp only [k12];fun_prop (disch:=positivity)
  have k3:ContDiffAt ℝ 1 (fun x=>k22 (B x) (n x)) O:=by
    simp only [k22];fun_prop (disch:=positivity)
  have ga:ContDiffAt ℝ 1 (fun x=>gravAreaBar (B x) (n x)) O:=by
    simp only [gravAreaBar];fun_prop (disch:=positivity)
  have gn:ContDiffAt ℝ 1 (fun x=>gravNormal0 (B x) (n x)) O:=by
    simp only [gravNormal0];fun_prop (disch:=positivity)
  have d1:ContDiffAt ℝ 1 (fun x=>dr11Bar (B x) (n x)) O:=by
    simp only [dr11Bar];fun_prop (disch:=positivity)
  have d2:ContDiffAt ℝ 1 (fun x=>dr12 (B x) (n x)) O:=by
    simp only [dr12];fun_prop
  have d3:ContDiffAt ℝ 1 (fun x=>dr21Bar (B x) (n x)) O:=by
    simp only [dr21Bar];fun_prop
  have d4:ContDiffAt ℝ 1 (fun x=>dr22 (B x) (n x)) O:=by
    simp only [dr22];fun_prop
  have aa:ContDiffAt ℝ 1 (fun x=>aBar (B x) (n x)) O:=by
    simp only [aBar];fun_prop (disch:=positivity)
  have cc:ContDiffAt ℝ 1 (fun x=>c0 (B x) (n x)) O:=by
    simp only [c0];fun_prop (disch:=positivity)
  have cd:ContDiffAt ℝ 1 (fun x=>cDot (B x) (n x)) O:=by
    simp only [cDot];fun_prop (disch:=positivity)
  have ex:ContDiffAt ℝ 1 (fun x=>extraBload (data (B x) 0)) O:=by
    change ContDiffAt ℝ 1 (fun x=>4*(B x).g^2*(B x).d*(B x).F*(B x).P*((B x).Q-3*(B x).P)) O
    fun_prop
  have exd:ContDiffAt ℝ 1 (fun x=>extraBloadDot (data (B x) 0)) O:=by
    change ContDiffAt ℝ 1 (fun x=>4*(B x).g^2*((dDot0 (B x)*(B x).F*(B x).P+
        (B x).d*fDot0 (B x)*(B x).P+(B x).d*(B x).F*pDot0 (B x))*((B x).Q-3*(B x).P)+
      (B x).d*(B x).F*(B x).P*(qDot0 (B x)-3*pDot0 (B x)))) O
    fun_prop
  have bb:ContDiffAt ℝ 1 (fun x=>b0 (B x) (n x) (th x)) O:=by
    simp only [b0];fun_prop (disch:=positivity)
  have bd:ContDiffAt ℝ 1 (fun x=>bDot (B x) (n x) (th x) (-(th x)^2)) O:=by
    simp only [bDot];fun_prop (disch:=positivity)
  change ContDiffAt ℝ 1 (fun x=>sBar (B x) (n x) (th x) (-(th x)^2)-2*(B x).d*g*(B x).rho) O ∧
    ContDiffAt ℝ 1 (fun x=>mBar (B x) (n x) (th x)) O ∧
    ContDiffAt ℝ 1 (fun x=>mixedFaceP (B x) (n x) (th x)) O ∧
    ContDiffAt ℝ 1 (fun x=>mixedFaceQ (B x) (n x)) O
  refine ⟨?_,?_,?_,?_⟩
  · simp only [sBar];fun_prop
  · simp only [mBar];fun_prop
  · simp only [mixedFaceP];fun_prop (disch:=positivity)
  · simp only [mixedFaceQ];fun_prop (disch:=positivity)

#print axioms angular_UV_smooth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
