import AdS4CFT3.TwistedChiralFactor
import AdS4CFT3.TwistedBetheFinite
/-! Four ABJM bifundamentals: cancellation of their parity sign, and
the elementary magnetic-flux insertion giving the rational Bethe
interaction.  Symmetric Ramond normalization leaves one minus sign
per pair relative to the rational hyper convention; it is kept explicit. -/
noncomputable section
namespace AdS4CFT3.TwistedABJMMatter
open Complex TwistedCircleProduct TwistedChiralFactor
abbrev Fl:=Fin 4
def matter (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (v:ℂ):ℂ:=
  factor d (n 0) (v+a 0)*factor d (n 1) (v+a 1)*factor (-d) (n 2) (-v+a 2)*factor (-d) (n 3) (-v+a 3)
def insertion (a:Fl→ℂ) (v:ℂ):ℂ:=
  weight (v+a 0)*weight (v+a 1)/(weight (-v+a 2)*weight (-v+a 3))
def Reg (a:Fl→ℂ) (v:ℂ):Prop:=regular (v+a 0) ∧ regular (v+a 1) ∧ regular (-v+a 2) ∧ regular (-v+a 3)
theorem gauge_invariant (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (v:ℂ) (k:ℤ) (tw:n 0+n 1+n 2+n 3=2):
    matter d n a (v+2*(Real.pi:ℂ)*k)=matter d n a v:=by
  have plus (z:ℂ):v+2*(Real.pi:ℂ)*k+z=(v+z)+2*(Real.pi:ℂ)*k:=by ring
  have minus (z:ℂ): -(v+2*(Real.pi:ℂ)*k)+z= (-v+z)+2*(Real.pi:ℂ)*(-k:ℤ):=by push_cast;ring
  have even:k*exponent d (n 0)+k*exponent d (n 1)+(-k)*exponent (-d) (n 2)+(-k)*exponent (-d) (n 3)=
      2*(k*(2*d+1-n 0-n 1)):=by unfold exponent;linear_combination k*tw
  have sign:((-1:ℂ)^(k*exponent d (n 0)))*((-1:ℂ)^(k*exponent d (n 1)))*((-1:ℂ)^((-k)*exponent (-d) (n 2)))*
      ((-1:ℂ)^((-k)*exponent (-d) (n 3)))=1:=by
    have nz:(-1:ℂ)≠0:=by norm_num
    rw [←zpow_add₀ nz,←zpow_add₀ nz,←zpow_add₀ nz,even,zpow_mul];norm_num
  unfold matter;rw [plus,plus,minus,minus,factor_shift,factor_shift,factor_shift,factor_shift]
  linear_combination (factor d (n 0) (v+a 0)*factor d (n 1) (v+a 1)*factor (-d) (n 2) (-v+a 2)*factor (-d) (n 3) (-v+a 3))*sign
theorem inc (d r:ℤ) {u:ℂ} (h:regular u):factor (d+1) r u=weight u*factor d r u:=by
  unfold factor;rw [show exponent (d+1) r=exponent d r+1 by unfold exponent;omega,zpow_add₀ (off_poles h),zpow_one,mul_comm]
theorem dec (d r:ℤ) {u:ℂ} (h:regular u):factor (d-1) r u=(weight u)⁻¹*factor d r u:=by
  unfold factor;rw [show exponent (d-1) r=exponent d r-1 by unfold exponent;omega,zpow_sub₀ (off_poles h),zpow_one,div_eq_mul_inv,mul_comm]
theorem flux_step (d:ℤ) (n:Fl→ℤ) {a:Fl→ℂ} {v:ℂ} (h:Reg a v):
    matter (d+1) n a v=insertion a v*matter d n a v:=by
  unfold matter insertion;rw [show -(d+1)=(-d)-1 by ring,inc _ _ h.1,inc _ _ h.2.1,dec _ _ h.2.2.1,dec _ _ h.2.2.2];simp only [div_eq_mul_inv,mul_inv];ring
def delta:ℂ:=(Real.pi:ℂ)/2
theorem f_add (u v:ℂ):fugacity (u+v)=fugacity u*fugacity v:=by unfold fugacity;rw [←exp_add];congr 1;ring
theorem half_add (u v:ℂ):half (u+v)=half u*half v:=by unfold half;rw [←exp_add];congr 1;ring
theorem f_neg (u:ℂ):fugacity (-u)=(fugacity u)⁻¹:=by unfold fugacity;rw [←exp_neg];congr 1;ring
theorem half_neg (u:ℂ):half (-u)=(half u)⁻¹:=by unfold half;rw [←exp_neg];congr 1;ring
theorem f_delta:fugacity delta=I:=by
  rw [fugacity,delta,mul_comm I,exp_mul_I];simp
theorem fne (u:ℂ):fugacity u≠0:=exp_ne_zero _
theorem one_sub {u:ℂ} (h:regular u):1-fugacity u≠0:=by
  have z:=denominator_ne h;rw [holonomy] at z;exact (div_ne_zero_iff.mp z).1
theorem symmetric (v:ℂ) (h:Reg (fun _=>delta) v):
    insertion (fun _=>delta) v= -Twisted.FiniteBethe.hyper ((fugacity v)⁻¹):=by
  let z:=fugacity v;let t:=half v;let c:=half delta
  have nz:z≠0:=fne v
  have nt:t≠0:=half_ne v
  have nc:c≠0:=half_ne delta
  have sq:t^2=z:=half_squared v
  have hp:1-z*I≠0:=by simpa only [f_add,f_delta] using one_sub h.1
  have hm:1-z⁻¹*I≠0:=by simpa only [f_add,f_delta,f_neg] using one_sub h.2.2.1
  have hi:I*(1-z*I)=z*(1+I*z⁻¹):=by field_simp [nz];ring_nf;simp [I_sq] <;>ring
  have nh:1+I*z⁻¹≠0:=by intro j;rw [j,mul_zero] at hi;exact (mul_ne_zero I_ne_zero hp) hi
  have ratio:weight (v+delta)/weight (-v+delta)=I*((1-I*z⁻¹)/(1+I*z⁻¹)):=by
    unfold weight;rw [half_add,half_add,f_add,f_add,f_delta,half_neg,f_neg]
    change (t*c/(1-z*I))/(t⁻¹*c/(1-z⁻¹*I))=_
    calc
      _=z*(1-I*z⁻¹)/(1-z*I):=by rw [←sq] at *;field_simp <;> ring
      _=I*((1-I*z⁻¹)/(1+I*z⁻¹)):=by
        rw [show I*((1-I*z⁻¹)/(1+I*z⁻¹))=(I*(1-I*z⁻¹))/(1+I*z⁻¹) by ring]
        apply (div_eq_div_iff hp nh).2
        linear_combination -(1-I*z⁻¹)*hi
  change (weight (v+delta)*weight (v+delta))/(weight (-v+delta)*weight (-v+delta))=_
  rw [←pow_two,←pow_two,←div_pow,ratio,mul_pow,I_sq,Twisted.FiniteBethe.hyper,div_pow];ring
end AdS4CFT3.TwistedABJMMatter
#print axioms AdS4CFT3.TwistedABJMMatter.flux_step
#print axioms AdS4CFT3.TwistedABJMMatter.symmetric
