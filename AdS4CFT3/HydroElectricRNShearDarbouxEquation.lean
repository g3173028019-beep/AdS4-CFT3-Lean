import AdS4CFT3.HydroElectricRNShearUVRetardedDictionary
/-!
# Desingularizing the actual RN tensor by its radial Darboux partner

In the inward optical coordinate D=−U∂ᵣ the canonical partner is
Y=P/(sr), DY=(U/r)Y−srH. Its potential is the regular
W=U[−3(1+a)/r³+4a/r⁴], with no inverse-square boundary singularity.
This starts the oscillatory-frequency estimate directly on the
existing ingoing solution, without solving an unrelated trial equation.
-/
noncomputable section
set_option maxHeartbeats 405000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
open AdS4CFT3.Scalar.Thermal

def radialLoad (a r:ℝ):ℝ:= -3*(1+a)/r^3+4*a/r^4
def partnerPotential (a r:ℝ):ℝ:=speed a r*radialLoad a r
def warp (a r:ℝ):ℝ:=speed a r/r
def warpD (a r:ℝ):ℝ:=speedD a r/r-speed a r/r^2
def Y {a:ℝ} (hot:a<3) (s:ℂ) (r:ℝ):ℂ:=complexFlux hot s r/(s*r)
def Yx {a:ℝ} (hot:a<3) (s:ℂ) (r:ℝ):ℂ:=(warp a r:ℂ)*Y hot s r-s*(r:ℂ)*complexField hot s r

theorem warp_jet {r:ℝ} (rp:0<r) (a:ℝ): HasDerivAt (warp a) (warpD a r) r:=by
  apply ((speed_jet rp a).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv
  unfold warpD;field_simp [rp.ne'] <;>ring

theorem exact_potential {r:ℝ} (rp:0<r) (a:ℝ):
    partnerPotential a r=(warp a r)^2-speed a r*warpD a r:=by
  unfold partnerPotential radialLoad warp warpD speedD
  rw [(speed_geometry rp a).2];field_simp [rp.ne'] <;>ring

theorem tensor_system {a r:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (hr:1<r):
    HasDerivAt (complexField hot s) (complexFlux hot s r/((r:ℂ)^2*(speed a r:ℂ))) r ∧
    HasDerivAt (complexFlux hot s) (s^2*(r:ℂ)^2*complexField hot s r/(speed a r:ℂ)) r:=by
  have W:=((Jost.selected_spec (rnSeed hot) 1 p).2.static (rnSeed hot))
  have r0:=Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne';have u0:=Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'
  refine ⟨(W.field r hr).hasDerivAt.congr_deriv ?_,(W.kg r hr).congr_deriv ?_⟩
  · unfold complexFlux complexField Jost.momentum Jost.principal;push_cast;field_simp [r0,u0] <;>ring
  · unfold Jost.density complexField;push_cast;ring

theorem partner_jet {a r:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (hr:1<r):
    HasDerivAt (Y hot s) (-Yx hot s r/(speed a r:ℂ)) r ∧
    HasDerivAt (Yx hot s) (-(s^2+(partnerPotential a r:ℂ))*Y hot s r/(speed a r:ℂ)) r:=by
  have rp:=zero_lt_one.trans hr
  have r0:=Complex.ofReal_ne_zero.mpr rp.ne';have u0:=Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'
  have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  obtain ⟨H,P⟩:=tensor_system hot p hr
  have W:HasDerivAt (Y hot s) (-Yx hot s r/(speed a r:ℂ)) r:=by
    apply (P.fun_div (X.const_mul s) (mul_ne_zero nz r0)).congr_deriv
    unfold Yx warp Y;push_cast;field_simp [r0,u0,nz] <;>ring
  refine ⟨W,?_⟩
  have A:=((warp_jet rp a).ofReal_comp.fun_mul W).fun_sub ((X.const_mul s).fun_mul H)
  apply A.congr_deriv
  rw [exact_potential rp];unfold Yx Y warp;push_cast;field_simp [r0,u0,nz] <;>ring

def phase (a:ℝ) (s:ℂ) (r:ℝ):ℂ:=Jost.clockFactor s (time a) r
def m {a:ℝ} (hot:a<3) (s:ℂ) (r:ℝ):ℂ:=Y hot s r/phase a s r
def n {a:ℝ} (hot:a<3) (s:ℂ) (r:ℝ):ℂ:=(Yx hot s r+s*Y hot s r)/phase a s r

theorem regularized_system {a r:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (hr:1<r):
    HasDerivAt (m hot s) (-n hot s r/(speed a r:ℂ)) r ∧
    HasDerivAt (n hot s) (-(2*s*n hot s r+(partnerPotential a r:ℂ)*m hot s r)/(speed a r:ℂ)) r:=by
  obtain ⟨A,B⟩:=partner_jet hot p nz hr
  have D:=Jost.clockFactor_jet (z:=s) (rnSeed hot) hr
  have d:phase a s r≠0:=Complex.exp_ne_zero _
  have u:=Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'
  change HasDerivAt (phase a s) (phase a s r*(s*(speed a r:ℂ)⁻¹)) r at D
  refine ⟨(A.fun_div D d).congr_deriv ?_,((B.fun_add (A.const_mul s)).fun_div D d).congr_deriv ?_⟩ <;>
    simp only [m,n] <;>field_simp [u,d] <;>ring

theorem true_horizon_data {a:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    Tendsto (m hot s) (𝓝[>](1:ℝ)) (𝓝 1) ∧ Tendsto (n hot s) (𝓝[>](1:ℝ)) (𝓝 0):=by
  let G:=rnAreal hot
  have IR:=TensorModuli.direct_ir G p
  have R:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](1:ℝ)) (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (show Tendsto (fun r:ℝ=>r) (𝓝[>]1) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have H:Tendsto (fun r=>complexField hot s r/phase a s r) (𝓝[>](1:ℝ)) (𝓝 1):=IR.field
  have P:Tendsto (fun r=>complexFlux hot s r/phase a s r) (𝓝[>](1:ℝ)) (𝓝 s):=by
    change Tendsto (fun r=>Jost.momentum (Jost.principal (speed a)) (TensorModuli.direct G s) r/Jost.clockFactor s (time a) r) _ _
    have f:=IR.canonical;simpa only [Complex.ofReal_one,one_pow,one_mul,mul_one,TensorModuli.equal_momentum] using f
  have M:Tendsto (m hot s) (𝓝[>](1:ℝ)) (𝓝 1):=by
    have F:=P.div (R.const_mul s) (by simpa only [mul_one] using nz)
    rw [mul_one,div_self nz] at F
    apply F.congr';filter_upwards with r
    change (complexFlux hot s r/phase a s r)/(s*(r:ℂ))=complexFlux hot s r/(s*(r:ℂ))/phase a s r
    ring
  have W:Tendsto (fun r:ℝ=>(warp a r:ℂ)) (𝓝[>]1) (𝓝 0):=by
    have w:=(warp_jet zero_lt_one a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp w
    simpa only [Function.comp_def,warp,speed,sub_self,zero_mul,zero_div,Complex.ofReal_zero] using J
  have N:=((W.mul M).sub ((R.const_mul s).mul H)).add (M.const_mul s)
  simp only [zero_mul,mul_one,zero_sub,neg_add_cancel] at N
  refine ⟨M,N.congr' ?_⟩;filter_upwards with r
  change (warp a r:ℂ)*m hot s r-s*(r:ℂ)*(complexField hot s r/phase a s r)+s*m hot s r=n hot s r
  unfold n m Yx;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
