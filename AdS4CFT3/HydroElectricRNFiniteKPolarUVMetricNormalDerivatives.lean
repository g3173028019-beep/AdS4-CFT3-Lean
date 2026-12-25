import AdS4CFT3.HydroElectricRNFiniteKPolarUVInvariantJets
import AdS4CFT3.HydroElectricRNFiniteKPolarUVTaylorCore
/-!
# Actual derivatives of the UV metric slope quotients

The true component slope divided by x has a regular
boundary extension. Its value and first right derivative
are respectively twice the metric x² source correction
and three times the metric x³ normal coefficient.
This derives the actual UV data of the global component
solution without assigning independent formal second or
third coefficients.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def inputUVData (A:Input) (M:BoundaryMetric) (G:BoundaryGauge) (μ E J:ℂ):UVData:=
  ⟨A.a,A.q,A.w,μ,M.S,M.Y,M.T,M.X,G.t/((A.a:ℂ)/μ),G.l/((A.a:ℂ)/μ),E,J,
    A.Φ 0,A.Φd 0,A.V 0,A.Vd 0⟩

lemma inputUV_K (A:Input) (M:BoundaryMetric) (G:BoundaryGauge) (μ E J:ℂ):
    (inputUVData A M G μ E J).K=(A.K:ℂ):=by simp [inputUVData,UVData.K,Input.K]
lemma inputUV_L (A:Input) (M:BoundaryMetric) (G:BoundaryGauge) (μ E J:ℂ) :
    (inputUVData A M G μ E J).L=3*(1+(A.a:ℂ)):=rfl

lemma regPhiAccel_zero {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) (μ E J:ℂ):
    regPhiAccel A 0=2*phi2 (inputUVData A M G μ E J):=by
  unfold regPhiAccel regAlpha regBeta phi2 inputUVData Input.K Input.b Background.fp
    Background.K UVData.K UVData.L
  rw [B.f0,B.H0,Hd]
  simp only [Input.K]
  push_cast
  norm_num
  ring

/-- The boundary value of every regular metric slope quotient
is twice its physical source coefficient. -/
theorem metric_rate_values {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) (μ E J:ℂ):
    let b:=inputUVData A M G μ E J
    let z:=boundaryFree M G
    rateS A z 0=2*s2 b ∧ rateY A z 0=2*y2 b ∧
    rateX A z 0=2*x2 b ∧ rateT A z 0=2*t2 b:=by
  dsimp only
  have s:rateS A (boundaryFree M G) 0=2*s2 (inputUVData A M G μ E J):=by
    unfold rateS s2 inputUVData UVData.K
    rw [quadU_zero O,B.f0,B.H0]
    simp [boundaryFree,Input.K] <;> ring
  have y:rateY A (boundaryFree M G) 0=2*y2 (inputUVData A M G μ E J):=by
    unfold rateY y2 inputUVData UVData.K UVData.L
    rw [B.f0,B.H0,Hd]
    push_cast
    simp [Input.K] <;> ring
  have x:rateX A (boundaryFree M G) 0=2*x2 (inputUVData A M G μ E J):=by
    unfold rateX x2
    rw [B.H0,s]
    simp [inputUVData] <;> ring
  refine ⟨s,y,x,?_⟩
  unfold rateT t2
  rw [B.f0,B.H0,x,y]
  simp [inputUVData] <;> ring

/-- The first actual right derivative of S′/x is three times
the cubic normal coefficient s3. -/
theorem rateS_normal_derivative {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) (μ E J:ℂ):
    HasDerivWithinAt (rateS A (boundaryFree M G))
      (3*s3 (inputUVData A M G μ E J)) (Ici 0) 0:=by
  obtain ⟨f,H,HdD,φ,φd,v,vd⟩:=input_right_derivatives O
  have f0:(A.f 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos 0 (by norm_num)).ne'
  have U:=quadU_right O (boundaryFree M G) B.H0
  apply ((H.neg.fun_div f f0).mul U).congr_deriv
  simp only [Pi.neg_apply]
  rw [quadU_zero O,B.f0,B.H0,Hd]
  simp [s3,inputUVData,UVData.K,UVData.L,Input.b,Background.fp,Background.K,Input.K,boundaryFree]
  push_cast
  ring

theorem rateY_normal_derivative {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) (μ E J:ℂ):
    HasDerivWithinAt (rateY A (boundaryFree M G))
      (3*y3 (inputUVData A M G μ E J)) (Ici 0) 0:=by
  obtain ⟨f,H,HdD,φ,φd,v,vd⟩:=input_right_derivatives O
  have f0:(A.f 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos 0 (by norm_num)).ne'
  have H0:(A.H 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.HPos 0 (by norm_num)).ne'
  have K0:(A.K:ℂ)≠0:=by rwa [B.H0] at H0
  have U:=quadU_right O (boundaryFree M G) B.H0
  have hf:=((hasDerivWithinAt_const 0 (Ici 0) (A.K:ℂ)).sub H).fun_div
    (f.const_mul 2) (mul_ne_zero (by norm_num) f0)
  have hH:=HdD.fun_div H H0
  have h:=(((hf.mul U).add (hH.mul φ)).add φd).add ((v.const_mul 4).fun_div H H0)
  apply h.congr_deriv
  simp only [Pi.sub_apply]
  rw [regPhiAccel_zero O B Hd μ E J,quadU_zero O,B.f0,B.H0,Hd]
  unfold y3 inputUVData UVData.K UVData.L Input.b Background.fp Background.K
  simp [Input.K,boundaryFree]
  push_cast
  norm_num
  have a0:(A.a:ℂ)≠0:=ofReal_ne_zero.mpr O.aPos.ne'
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  field_simp [a0,q0] <;> ring

theorem rateX_normal_derivative {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) (μ E J:ℂ):
    HasDerivWithinAt (rateX A (boundaryFree M G))
      (3*x3 (inputUVData A M G μ E J)) (Ici 0) 0:=by
  obtain ⟨_,H,_,_,_,_,_⟩:=input_right_derivatives O
  have f0:(A.f 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos 0 (by norm_num)).ne'
  apply ((((hasDerivWithinAt_const 0 (Ici 0) (A.K:ℂ)).sub H).mul
    (quadΞ_right O (boundaryFree M G))).sub
    ((rateS_normal_derivative O B Hd μ E J).const_mul (A.w/(A.q:ℂ)))).congr_deriv
  unfold quadΞ
  rw [primitive_zero,B.f0,Hd]
  simp [x3,inputUVData,UVData.L,boundaryFree,Pi.sub_apply]
  push_cast
  norm_num
  ring

theorem rateT_normal_derivative {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) {μ E J:ℂ}
    (R:UVRelations (inputUVData A M G μ E J)):
    HasDerivWithinAt (rateT A (boundaryFree M G))
      (3*t3 (inputUVData A M G μ E J)) (Ici 0) 0:=by
  obtain ⟨f,H,_,_,_,_,_⟩:=input_right_derivatives O
  have f0:(A.f 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos 0 (by norm_num)).ne'
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  let z:=boundaryFree M G
  have X:=rateX_normal_derivative O B Hd μ E J
  have Y:=rateY_normal_derivative O B Hd μ E J
  have T:HasDerivWithinAt (quadMetric A z) 0 (Ici 0) 0:=(metric_boundary_first_derivatives O z).2.2.2
  have W:=radius_mul_right (quadWC O z)
  have c:= (hasDerivWithinAt_const 0 (Ici 0) A.w).fun_div (f.const_mul (A.q:ℂ)) (mul_ne_zero q0 f0)
  have m:=((hasDerivWithinAt_const 0 (Ici 0) (A.K:ℂ)).sub H).fun_div
    (f.const_mul 2) (mul_ne_zero (by norm_num) f0)
  have k:HasDerivWithinAt (fun u:ℝ=>4*((u:ℂ)*quadW A z u)/((A.q:ℂ)*(A.f u:ℂ)))
      ((4*quadW A z 0*((A.q:ℂ)*(A.f 0:ℂ))-4*(0:ℂ)*quadW A z 0*((A.q:ℂ)*(A.b 0).fp))/
        ((A.q:ℂ)*(A.f 0:ℂ))^2) (Ici 0) 0:=by
    apply ((W.const_mul 4).fun_div (f.const_mul (A.q:ℂ)) (mul_ne_zero q0 f0)).congr_deriv
    norm_num <;> ring
  have h:=(((c.mul X).sub (m.mul T)).sub k).sub Y
  have e:∀u:ℝ,rateT A z u=A.w/((A.q:ℂ)*(A.f u:ℂ))*rateX A z u-
      ((A.K:ℂ)-(A.H u:ℂ))/(2*(A.f u:ℂ))*quadMetric A z u-
      4*((u:ℂ)*quadW A z u)/((A.q:ℂ)*(A.f u:ℂ))-rateY A z u:=by
    intro u
    unfold rateT
    ring
  apply (h.congr (fun u _=>e u) (e 0)).congr_deriv
  · have fP:(A.b 0).fp=0:=by simp [Input.b,Background.fp]
    simp only [Pi.sub_apply]
    rw [fP,B.f0,B.H0,Hd]
    change _=_
    dsimp [z] at *
    rw [quadMetric_boundary O B,quadW_boundary O B]
    unfold t3 inputUVData UVData.L UVData.W UVData.ν
    push_cast
    norm_num
    have a0:(A.a:ℂ)≠0:=ofReal_ne_zero.mpr O.aPos.ne'
    have μ0:μ≠0:=R.μ0
    field_simp [a0,μ0,q0] <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
