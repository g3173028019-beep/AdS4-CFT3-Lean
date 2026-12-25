import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredPartials
import AdS4CFT3.ThermalHairHomogeneousActualRawChartHessianDet
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientPositiveSourceMinor

/-! # Exact physical raw source Jacobian determinant at a source-free hairy saddle

The actual sources are T=K/(4π), j=α(κ−χ), α=R√R a.
At a source-free saddle, all derivative terms of α in j cancel.
The genuine ordinary raw two-control derivative determinant is
−[2a⁴ R√R/(4π)] times the measured temperature/ratio minor.
This is an exact finite-amplitude identity, not a truncated
Landau Hessian or a fixed-radius assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientMeasuredSources (P Q:(ℝ×ℝ)→ℝ) (χ₀ κ:ℝ) (x:ℝ×ℝ):ℝ×ℝ:=
  let R:=freeQuotientHorizonRadius x.1 x.2
  (freeQuotientMeasuredGravity Q x/(4*Real.pi),R*Real.sqrt R*x.1*(κ-freeQuotientMeasuredRatio P χ₀ x))

theorem free_quotient_raw_source_det_at_source_free
    {P Q:(ℝ×ℝ)→ℝ} {χ₀ κ a c:ℝ}
    (PD:DifferentiableAt ℝ P (a^2,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    (pos:0<1-a^2*c) (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    {L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)} (D:HasFDerivAt (freeQuotientMeasuredSources P Q χ₀ κ) L (a,c)):
    let R:=freeQuotientHorizonRadius a c
    realPlaneMapDet L= -(2*a^4*R*Real.sqrt R/(4*Real.pi))*freeQuotientTemperatureRatioMinor P Q a c:=by
  let R:=freeQuotientHorizonRadius a c
  have Rp:=free_quotient_radius_pos pos
  obtain ⟨Ka,Kc⟩:=free_quotient_gravity_partials QD
  obtain ⟨Pa,Pc⟩:=free_quotient_ratio_partials (χ₀:=χ₀) PD pos
  have Ra:=free_quotient_radius_derivative (hasDerivAt_id' a) (hasDerivAt_const a c) pos
  have Rc:=free_quotient_radius_derivative (hasDerivAt_const c a) (hasDerivAt_id' c) pos
  have αa:=((Ra.mul (Ra.sqrt Rp.ne')).mul (hasDerivAt_id' a))
  have αc:=((Rc.mul (Rc.sqrt Rp.ne')).mul (hasDerivAt_const c a))
  have aj:=αa.fun_mul (Pa.const_sub κ)
  have cj:=αc.fun_mul (Pc.const_sub κ)
  let qa:=Q (a^2,c)+a^2*fderiv ℝ Q (a^2,c) (1,0)
  let qc:=fderiv ℝ Q (a^2,c) (0,1)
  let pa:=P (a^2,c)+a^2*fderiv ℝ P (a^2,c) (1,0)-c/(2*(1-a^2*c))
  let pc:=fderiv ℝ P (a^2,c) (0,1)-1/(2*(1-a^2*c))
  have ja:HasDerivAt (fun s=>(freeQuotientMeasuredSources P Q χ₀ κ (s,c)).2)
      (-(R*Real.sqrt R*a)*(2*a*pa)) a:=by
    apply aj.congr_deriv
    rw [zero,sub_self]
    simp [R,pa] <;> ring
  have jc:HasDerivAt (fun s=>(freeQuotientMeasuredSources P Q χ₀ κ (a,s)).2)
      (-(R*Real.sqrt R*a)*(a^2*pc)) c:=by
    apply cj.congr_deriv
    rw [zero,sub_self]
    simp [R,pc] <;> ring
  have aJet:HasDerivAt (fun s:ℝ=>(s,c)) ((1:ℝ),0) a:=(hasDerivAt_id' a).prodMk (hasDerivAt_const a c)
  have cJet:HasDerivAt (fun s:ℝ=>(a,s)) ((0:ℝ),1) c:=(hasDerivAt_const c a).prodMk (hasDerivAt_id' c)
  have AJ:=D.comp_hasDerivAt a aJet
  have CJ:=D.comp_hasDerivAt c cJet
  have ea:L (1,0)=(2*a*qa/(4*Real.pi),-(R*Real.sqrt R*a)*(2*a*pa)):=AJ.unique ((Ka.div_const (4*Real.pi)).prodMk ja)
  have ec:L (0,1)=(a^2*qc/(4*Real.pi),-(R*Real.sqrt R*a)*(a^2*pc)):=CJ.unique ((Kc.div_const (4*Real.pi)).prodMk jc)
  unfold realPlaneMapDet
  rw [ea,ec]
  change _=-(2*a^4*R*Real.sqrt R/(4*Real.pi))*freeQuotientTemperatureRatioMinor P Q a c
  unfold freeQuotientTemperatureRatioMinor qa qc pa pc
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms free_quotient_raw_source_det_at_source_free
end AdS4CFT3.Scalar.Thermal.Homogeneous
