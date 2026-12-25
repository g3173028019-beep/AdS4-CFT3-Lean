import AdS4CFT3.ThermalHairBaldRealGeneralClock
import AdS4CFT3.ThermalHairBaldRealGeneralCanonical
import AdS4CFT3.ThermalHairJostIndicialExistence
import AdS4CFT3.ThermalHairJostJacobiSystem

/-!
# Existence of an actual normalized real ingoing KG scalar at general R

The global singular Volterra construction and first regular normal
trace are instantiated on the precise bald Einstein–BF background.
Taking the real part of the entire complex solution at real Laplace
frequency produces the true real scalar KG solution. The stationary
value and canonical normal are exactly expressed in the physical
future optical phase, including the finite first derivative at R.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

theorem actual_background {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    Jost.Background R (tipSlope R) (load lam R) (RealWeyl.f R) (load lam) (optical R):=by
  refine ⟨rp,slope_positive rp hot,?_,fun r h=>RealWeyl.exterior_speed_pos rp hot h,
    exact_speed_normal rp,?_,?_,fun r h=>optical_jet rp hot h⟩
  · intro r hr
    exact (actual_speed_jet (R:=R) (rp.trans hr)).continuousAt.continuousWithinAt
  · unfold load;fun_prop
  · have C:ContinuousAt (load lam) R:=by unfold load;fun_prop
    exact C.tendsto.mono_left nhdsWithin_le_nhds

structure Incoming (R lam z : ℝ) where
  phi : ℝ→ℝ
  mom : ℝ→ℝ
  advanced : ℝ→ℝ
  normal : ℝ→ℝ
  tipNormal : ℝ
  equations : PhysicalScalar R lam z phi mom
  advancedValue : ∀r>R,phi r=phase R z r*advanced r
  advancedNormal : ∀r>R,mom r=r^2*phase R z r*(RealWeyl.f R r*normal r+z*advanced r)
  advancedJet : ∀r>R,HasDerivAt advanced (normal r) r
  tip : Tendsto advanced (𝓝[>]R) (𝓝 1)
  tipJet : Tendsto normal (𝓝[>]R) (𝓝 tipNormal)
  indicialValue : tipNormal=(load lam R-2*z*R)/(R^2*(tipSlope R+2*z))

theorem real_phase_coercion (R z r : ℝ):
    Jost.clockFactor (z:ℂ) (optical R) r=(phase R z r:ℂ):=by
  rw [Jost.clockFactor,phase,Complex.ofReal_exp];norm_cast

theorem actual_real_incoming {R lam z : ℝ} (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z):
    Nonempty (Incoming R lam z):=by
  let G:=actual_background (lam:=lam) rp hot
  have Z:0≤(z:ℂ).re:=by simpa
  obtain ⟨h,E,M⟩:=G.exists_master_seed Z (1:ℂ)
  have d:=E.regular_derivative G Z
  let ψ:=Jost.staticField (z:ℂ) (optical R) h
  let mom:=Jost.momentum (Jost.principal (RealWeyl.f R)) ψ
  let φr:=fun r=>(ψ r).re
  let mr:=fun r=>(mom r).re
  let A:=fun r=>(h r).re
  let N:=fun r=>(deriv h r).re
  let tipN:ℝ:=(Jost.indicial R (tipSlope R) (load lam R) (z:ℂ) 1).re
  have S:=M.static G
  have H:PhysicalScalar R lam z φr mr:=by
    constructor
    · intro r hr
      have D:=S.field r hr
      have j:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r D.hasDerivAt
      apply j.congr_deriv
      have f:=RealWeyl.exterior_speed_pos rp hot hr
      have p:=rp.trans hr
      change (deriv ψ r).re= ((↑(r^2*RealWeyl.f R r):ℂ)*deriv ψ r).re/(r^2*RealWeyl.f R r)
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      field_simp [p.ne',f.ne']
    · intro r hr
      have j:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (S.kg r hr)
      apply j.congr_deriv
      change (((load lam r:ℂ)+(z:ℂ)^2*(Jost.density (RealWeyl.f R) r:ℂ))*ψ r).re=_
      have e:(load lam r:ℂ)+(z:ℂ)^2*(Jost.density (RealWeyl.f R) r:ℂ)=((load lam r+z^2*Jost.density (RealWeyl.f R) r:ℝ):ℂ):=by norm_cast
      rw [e,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];dsimp [Jost.density,φr];ring
  have value:∀r>R,φr r=phase R z r*A r:=by
    intro r hr
    dsimp [φr,ψ,A,Jost.staticField];rw [real_phase_coercion];simp [Complex.mul_re]
  have normal:∀r>R,mr r=r^2*phase R z r*(RealWeyl.f R r*N r+z*A r):=by
    intro r hr
    dsimp [mr,mom,ψ,N,A]
    rw [Jost.staticField_momentum G M hr,real_phase_coercion]
    change ((↑(phase R z r):ℂ)*((↑(r^2*RealWeyl.f R r):ℂ)*deriv h r+(z:ℂ)*(r:ℂ)^2*h r)).re=_
    have e:(z:ℂ)*(r:ℂ)^2=((z*r^2:ℝ):ℂ):=by norm_cast
    rw [e]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    ring
  have tip:Tendsto A (𝓝[>]R) (𝓝 1):=by
    have t:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact Complex.continuous_re.continuousAt.tendsto.comp t
  have tipD:Tendsto N (𝓝[>]R) (𝓝 tipN):=Complex.continuous_re.continuousAt.tendsto.comp d
  refine ⟨⟨φr,mr,A,N,tipN,H,value,normal,?_,tip,tipD,?_⟩⟩
  · intro r hr
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (M.field r hr).hasDerivAt
  · unfold tipN Jost.indicial
    have D:0<tipSlope R+2*z:=by linarith [slope_positive rp hot]
    have e:((load lam R:ℂ)-2*(z:ℂ)*(R:ℂ))*1/((R:ℂ)^2*((tipSlope R:ℂ)+2*(z:ℂ)))=
        (((load lam R-2*z*R)/(R^2*(tipSlope R+2*z)):ℝ):ℂ):=by push_cast;ring
    rw [e,Complex.ofReal_re]

#print axioms actual_background
#print axioms actual_real_incoming
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
