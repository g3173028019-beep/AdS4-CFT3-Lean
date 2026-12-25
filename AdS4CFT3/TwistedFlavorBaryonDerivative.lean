import AdS4CFT3.TwistedFlavorBaryonMoment
/-! # Baryonic derivative of the unequal-flavor square-root coefficient -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def dprod (D:Charges):ℝ:=D.b*D.c*D.d+D.a*D.c*D.d-D.a*D.b*D.d-D.a*D.b*D.c
def response (D:Charges)(k:ℝ):ℝ:=μk D k/3*(1/D.a+1/D.b-1/D.c-1/D.d)
theorem product_log_derivative {D:Charges}(H:D.positive):dprod D=D.prod*(1/D.a+1/D.b-1/D.c-1/D.d):=by
  rcases H with ⟨a,b,c,d⟩;unfold dprod Charges.prod;field_simp [a.ne',b.ne',c.ne',d.ne'] <;>ring
theorem flavor_product_deriv (p:Region)(η:ℝ):HasDerivAt (fun x=>(sortedD p x).prod) (dprod (sortedD p η)) η:=by
  have a:HasDerivAt (fun x=>(sortedD p x).a) 1 η:=((hasDerivAt_id' η).const_add (Real.pi/2)).sub_const _
  have b:HasDerivAt (fun x=>(sortedD p x).b) 1 η:=((hasDerivAt_id' η).const_add (Real.pi/2)).add_const _
  have c:HasDerivAt (fun x=>(sortedD p x).c) (-1) η:=((hasDerivAt_id' η).const_sub (Real.pi/2)).sub_const _
  have d:HasDerivAt (fun x=>(sortedD p x).d) (-1) η:=((hasDerivAt_id' η).const_sub (Real.pi/2)).add_const _
  apply (((a.mul b).mul c).mul d).congr_deriv;unfold dprod;simp only [Pi.mul_apply];ring
theorem physical_response_deriv {p:Region}{η:ℝ}(h:Independent.allowed p η)(k:ℝ):
    HasDerivAt (fun x=>2*μk (sortedD p x) k/3) (response (sortedD p η) k) η:=by
  let D:=sortedD p η;have H:D.positive:=sorted_pos h
  have pos:0<2*D.prod:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.prod;positivity
  have μp:0<price D:=price_pos H
  have de:HasDerivAt (fun x=>price (sortedD p x)) (2*dprod D/(2*price D)) η:=by
    exact ((flavor_product_deriv p η).const_mul 2).sqrt pos.ne'
  apply (((de.const_mul (Real.sqrt k)).const_mul 2).div_const 3).congr_deriv
  have eq:(price D)^2=2*D.prod:=Real.sq_sqrt pos.le
  change 2*(Real.sqrt k*(2*dprod D/(2*price D)))/3=response D k
  rw [product_log_derivative H];unfold response μk
  let v:=1/D.a+1/D.b-1/D.c-1/D.d
  change 2*(Real.sqrt k*(2*(D.prod*v)/(2*price D)))/3=Real.sqrt k*price D/3*v
  field_simp [μp.ne'];linear_combination -(Real.sqrt k)*v*eq
#print axioms physical_response_deriv
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
