import AdS4CFT3.ThermalPatch

/-! Two physical boundary exponents and one retarded (ingoing) horizon exponent
reduce the Lorentzian KG equation to an actual Gauss equation in u=r⁻². -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def horizonExp (ω:ℂ):ℂ:= -I*ω/2
def betaMinus (nu:ℝ):ℝ:=(3/2-nu)/2
def thermalMass (nu:ℝ):ℝ:=nu^2-9/4
def angularSpec (xi:ℝ):ℝ:=1/4+xi^2
def gaussA (omega:ℂ)(beta xi:ℝ):ℂ:=horizonExp omega+(beta:ℂ)-1/4+I*(xi:ℂ)/2
def gaussB (omega:ℂ)(beta xi:ℝ):ℂ:=horizonExp omega+(beta:ℂ)-1/4-I*(xi:ℂ)/2
def horizonC (omega:ℂ):ℂ:=1+2*horizonExp omega
def forwardGauss (a b c:ℂ)(F:ℝ→ℂ)(u:ℝ):ℂ:=(u:ℂ)*(1-u)*deriv (deriv F) u+(c-(a+b+1)*u)*deriv F u-a*b*F u
def radialWeight (p q:ℂ)(u:ℝ):ℂ:=posPower p (1-u)*posPower q u
private def drift (p q:ℂ)(u:ℝ):ℂ:=q/(u:ℂ)-p/(1-u)
private def driftD (p q:ℂ)(u:ℝ):ℂ:= -q/(u:ℂ)^2-p/(1-u)^2

private theorem weightD (p q:ℂ){u:ℝ}(hu:u∈Ioo 0 1):HasDerivAt (radialWeight p q) (drift p q u*radialWeight p q u) u:=by
  have Z:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.1.ne'
  have T:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
  have dl:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first | rfl | norm_num
  have J:=((posPower_deriv p (sub_pos.mpr hu.2)).scomp u dl).mul (posPower_deriv q hu.1)
  apply J.congr_deriv;unfold drift radialWeight;rw[Complex.real_smul];dsimp only[Function.comp_apply];push_cast;field_simp[Z,T] <;> ring

private theorem drift_has (p q:ℂ){u:ℝ}(hu:u∈Ioo 0 1):HasDerivAt (drift p q) (driftD p q u) u:=by
  have Z:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.1.ne'
  have T:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
  have I':HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=by simpa only[id_eq,Complex.ofReal_one] using (hasDerivAt_id u).ofReal_comp
  have J:=((hasDerivAt_const u q).div I' Z).sub ((hasDerivAt_const u p).div ((hasDerivAt_const u (1:ℂ)).sub I') T)
  apply J.congr_deriv;unfold driftD;simp only[Pi.sub_apply];ring

private theorem conjugate_jets (p q:ℂ)(h:ℝ→ℂ){u:ℝ}(hu:u∈Ioo 0 1)(h1:∀v∈Ioo 0 1,DifferentiableAt ℝ h v)(h2:DifferentiableAt ℝ (deriv h) u):
    deriv (fun x=>radialWeight p q x*h x) u=radialWeight p q u*(deriv h u+drift p q u*h u) ∧
    deriv (deriv (fun x=>radialWeight p q x*h x)) u=radialWeight p q u*(deriv (deriv h) u+2*drift p q u*deriv h u+((drift p q u)^2+driftD p q u)*h u):=by
  have DD(v:ℝ)(hv:v∈Ioo 0 1):deriv (fun x=>radialWeight p q x*h x) v=radialWeight p q v*(deriv h v+drift p q v*h v):=by
    have J:=((weightD p q hv).fun_mul (h1 v hv).hasDerivAt).deriv;rw[J];ring
  have N:deriv (fun x=>radialWeight p q x*h x) =ᶠ[𝓝 u] fun x=>radialWeight p q x*(deriv h x+drift p q x*h x):=(show ∀ᶠ v in 𝓝 u,v∈Ioo 0 1 from isOpen_Ioo.mem_nhds hu).mono DD
  refine ⟨DD u hu,N.deriv_eq.trans ?_⟩
  have T:=((weightD p q hu).fun_mul (h2.hasDerivAt.add ((drift_has p q hu).fun_mul (h1 u hu).hasDerivAt))).deriv
  convert T using 1 <;> first | rfl | (simp only[Pi.add_apply,Pi.mul_apply];ring)

private theorem mass_indicial (s:ℝ):thermalMass s=4*betaMinus s*(betaMinus s-3/2):=by unfold thermalMass betaMinus;ring
private theorem horizon_indicial (ω:ℂ):ω^2/4= -(horizonExp ω)^2:=by unfold horizonExp;rw[div_pow,mul_pow,neg_sq,Complex.I_sq];ring
private theorem gaussProduct (ω:ℂ)(β ξ:ℝ):gaussA ω β ξ*gaussB ω β ξ=(horizonExp ω+(β:ℂ)-1/4)^2+(ξ:ℂ)^2/4:=by
  unfold gaussA gaussB
  rw[show ∀x y:ℂ,(x+y)*(x-y)=x^2-y^2 by intro x y;ring,div_pow,mul_pow,I_sq];ring

private theorem rational0 (p q x v:ℂ)(h0:x≠0)(h1:1-x≠0):
  x*(1-x)*((q/x-p/(1-x))^2+(-q/x^2-p/(1-x)^2))-(1+x)/2*(q/x-p/(1-x))+
  (-(p^2)/(1-x)-(1/4+v^2)/4-(4*q*(q-3/2))/(4*x))= -((p+q-1/4)^2+v^2/4):=by
  field_simp[h0,h1] <;> ring

/-- Genuine Frobenius conjugation, with no on-shell or regularity premise
on the reduced field other than the differentiability needed for KG. ν may
have either sign: the mass remains the same and its two boundary bases swap. -/
theorem compact_gauss (omega:ℂ)(nu xi:ℝ)(h:ℝ→ℂ){u:ℝ}(hu:u∈Ioo 0 1)(h1:∀v∈Ioo 0 1,DifferentiableAt ℝ h v)(h2:DifferentiableAt ℝ (deriv h) u):
  compactKG omega (thermalMass nu) (angularSpec xi) (fun x=>radialWeight (horizonExp omega) (betaMinus nu) x*h x) u=
  radialWeight (horizonExp omega) (betaMinus nu) u*forwardGauss (gaussA omega (betaMinus nu) xi) (gaussB omega (betaMinus nu) xi) (1-(nu:ℂ)) h u:=by
  let p:=horizonExp omega
  let q:ℂ:=betaMinus nu
  have Z:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.1.ne'
  have T:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
  have D:=conjugate_jets p q h hu h1 h2
  have E:((u:ℂ)*(1-u)*2*drift p q u-(1+(u:ℂ))/2)=(1-(nu:ℂ))-(gaussA omega (betaMinus nu) xi+gaussB omega (betaMinus nu) xi+1)*u:=by
    unfold drift gaussA gaussB p q betaMinus;push_cast;field_simp[Z,T] <;> ring
  have V: (u:ℂ)*(1-u)*((drift p q u)^2+driftD p q u)-(1+(u:ℂ))/2*drift p q u+
      (omega^2/(4*(1-u))-(angularSpec xi:ℂ)/4-(thermalMass nu:ℂ)/(4*u))= -(gaussA omega (betaMinus nu) xi*gaussB omega (betaMinus nu) xi):=by
    rw[gaussProduct,mass_indicial,show omega^2/(4*(1-(u:ℂ)))=omega^2/4/(1-u) by rw[div_div],horizon_indicial]
    unfold drift driftD angularSpec;push_cast;exact rational0 p q u xi Z T
  unfold compactKG forwardGauss;rw[D.1,D.2]
  dsimp only;linear_combination (radialWeight p q u*deriv h u)*E+(radialWeight p q u*h u)*V

#print axioms compact_gauss
end
end AdS4CFT3.Scalar.Thermal
