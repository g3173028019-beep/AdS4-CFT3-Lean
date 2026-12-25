import AdS4CFT3.ThermalHairBaldRealGeneralComplexBoundary

/-!
# The analytic complex family induces the very same real physical pencil

At a real nonnegative Laplace exponent, project the selected
retarded seed and its original KG momentum to their real parts.
This gives a normalized actual real Incoming packet, with the
strong real BF source and finite part equal to the real parts of
the two complex analytic scattering data. Thus continuity of the
actual real response is not an assumption or unrelated shooting
parameter.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z : ℝ}
def project (ψ : ℝ→ℂ) (r : ℝ):ℝ:=(ψ r).re

theorem project_jet {ψ : ℝ→ℂ} {v : ℂ} {r : ℝ} (j : HasDerivAt ψ v r):
    HasDerivAt (project ψ) v.re r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r j

def projectNormal (R : ℝ) (ψ : ℝ→ℂ):ℝ→ℝ:=
  project (Jost.momentum (Jost.principal (RealWeyl.f R)) ψ)

theorem projected_scalar_rows (rp : 0<R) (hot : 1<3*R^2) {ψ : ℝ→ℂ}
    (S : Jost.StaticWave R ((z:ℂ)^2) (RealWeyl.f R) (load lam) ψ):
    PhysicalScalar R lam z (project ψ) (projectNormal R ψ):=by
  constructor
  · intro r hr
    have j:=project_jet (S.field r hr).hasDerivAt
    apply j.congr_deriv
    have f:=RealWeyl.exterior_speed_pos rp hot hr
    have p:=rp.trans hr
    change (deriv ψ r).re= ((↑(r^2*RealWeyl.f R r):ℂ)*deriv ψ r).re/(r^2*RealWeyl.f R r)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp [p.ne',f.ne']
  · intro r hr
    have j:=project_jet (S.kg r hr)
    apply j.congr_deriv
    change (((load lam r:ℂ)+(z:ℂ)^2*(Jost.density (RealWeyl.f R) r:ℂ))*ψ r).re=_
    have e:(load lam r:ℂ)+(z:ℂ)^2*(Jost.density (RealWeyl.f R) r:ℂ)=
      ((load lam r+z^2*Jost.density (RealWeyl.f R) r:ℝ):ℂ):=by norm_cast
    rw [e,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];dsimp [Jost.density,project];ring

def selectedIncoming (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z):Incoming R lam z:=by
  let G:=actual_background (lam:=lam) rp hot
  let h:=Jost.selected G 1 (z:ℂ)
  let ψ:=Jost.outgoingField G 1 (z:ℂ)
  let φ:=project ψ
  let mom:=projectNormal R ψ
  let A:=project h
  let N:=project (deriv h)
  have Z:0≤(z:ℂ).re:=by simpa
  have E:=(Jost.selected_spec G 1 Z).1
  have M:=(Jost.selected_spec G 1 Z).2
  let d:=Jost.indicial R (tipSlope R) (load lam R) (z:ℂ) 1
  refine ⟨φ,mom,A,N,d.re,projected_scalar_rows rp hot (M.static G),?_,?_,?_,?_,?_,?_⟩
  · intro r hR
    unfold φ ψ A project Jost.outgoingField Jost.staticField
    rw [real_phase_coercion];simp [Complex.mul_re,h]
  · intro r hR
    unfold mom projectNormal ψ project N A Jost.outgoingField
    rw [Jost.staticField_momentum G M hR,real_phase_coercion]
    change ((↑(phase R z r):ℂ)*((↑(r^2*RealWeyl.f R r):ℂ)*deriv h r+(z:ℂ)*(r:ℂ)^2*h r)).re=_
    have e:(z:ℂ)*(r:ℂ)^2=((z*r^2:ℝ):ℂ):=by norm_cast
    rw [e]
    simp only [project,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    ring
  · intro r hR
    exact project_jet (M.field r hR).hasDerivAt
  · have t:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact Complex.continuous_re.continuousAt.tendsto.comp t
  · exact Complex.continuous_re.continuousAt.tendsto.comp (E.regular_derivative G Z)
  · unfold d Jost.indicial
    have e:((load lam R:ℂ)-2*(z:ℂ)*(R:ℂ))*1/((R:ℂ)^2*((tipSlope R:ℂ)+2*(z:ℂ)))=
        (((load lam R-2*z*R)/(R^2*(tipSlope R+2*z)):ℝ):ℂ):=by push_cast;ring
    rw [e,Complex.ofReal_re]

theorem selected_field_def (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z):
    (selectedIncoming (lam:=lam) rp hot zp).phi=
      project (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 (z:ℂ)):=rfl

theorem selected_normal_def (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z):
    (selectedIncoming (lam:=lam) rp hot zp).mom=
      projectNormal R (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 (z:ℂ)):=rfl

theorem projected_bfX {ψ : ℝ→ℂ} {r : ℝ} (p : 0<r):
    canonicalY (project ψ) r=(Jost.bfX ψ r).re:=by
  rw [Jost.bfX,weight_is_canonical p]
  simp only [canonicalY,project,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem projected_bfY {ψ : ℝ→ℂ} (rp : 0<R) (hot : 1<3*R^2) {r : ℝ} (h : R<r):
    originalN R (project ψ) (projectNormal R ψ) r=(Jost.bfY ψ r).re:=by
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  rw [Jost.bfY,weight_is_canonical p,Jost.bfX,weight_is_canonical p]
  unfold originalN projectNormal project Jost.momentum Jost.principal
  have e:(3:ℂ)*((↑(r*sqrt r):ℂ)*ψ r)/2=((3/2:ℝ):ℂ)*((↑(r*sqrt r):ℂ)*ψ r):=by push_cast;ring
  rw [e]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  field_simp [p.ne',f.ne'] <;> ring

theorem projected_BF_trace (rp : 0<R) (hot : 1<3*R^2) {ψ : ℝ→ℂ} {α β : ℂ}
    (H : Jost.BFTrace ψ α β):
    RealWeyl.StrongBF (fun r=>log r) (canonicalY (project ψ)) (originalN R (project ψ) (projectNormal R ψ)) α.re β.re:=by
  constructor
  · have j:=Complex.continuous_re.continuousAt.tendsto.comp H.response
    change Tendsto (fun r=>(Jost.bfX ψ r-α*Jost.logC r).re) atTop (𝓝 β.re) at j
    apply j.congr'
    filter_upwards [eventually_gt_atTop R] with r h
    rw [projected_bfX (rp.trans h)]
    simp [Jost.logC,Complex.mul_re,Complex.sub_re];ring
  · have j:=Complex.continuous_re.continuousAt.tendsto.comp H.slope
    change Tendsto (fun r=>(Jost.logC r*(Jost.bfY ψ r-α)).re) atTop (𝓝 (0:ℂ).re) at j
    apply (show Tendsto (fun r=>(Jost.logC r*(Jost.bfY ψ r-α)).re) atTop (𝓝 0) by simpa using j).congr'
    filter_upwards [eventually_gt_atTop R] with r h
    rw [projected_bfY rp hot h]
    simp [Jost.logC,Complex.mul_re,Complex.sub_re]

theorem selected_real_BF_trace (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z) {α β : ℂ}
    (H : Jost.BFTrace (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 (z:ℂ)) α β):
    RealWeyl.StrongBF (fun r=>log r) (canonicalY (selectedIncoming (lam:=lam) rp hot zp).phi)
      (originalN R (selectedIncoming (lam:=lam) rp hot zp).phi (selectedIncoming (lam:=lam) rp hot zp).mom) α.re β.re:=by
  rw [selected_field_def,selected_normal_def]
  exact projected_BF_trace rp hot H

#print axioms selectedIncoming
#print axioms selected_real_BF_trace
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
