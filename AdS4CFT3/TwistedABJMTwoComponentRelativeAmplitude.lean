import AdS4CFT3.TwistedABJMGeneralUnbalancedComponentMonomials
/-! # Two unbalanced actual components: exact relative amplitude quantization

When all finite nonzero roots lie in two true divisor
components, equal total gauge ranks force opposite imbalances.
The arbitrary common component amplitudes therefore survive
in the global Cartan equation only through their ratio. Once
the two actual bounded path monomials are specified, the
ratio to the power k times the imbalance is a fixed chemical
and topological fugacity monomial. This is independent of
the exterior link equations; the latter are still necessary
to determine a common scale and the existence of a genuine
nearby regular Bethe solution. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem two_component_relative_power
    {a b p q τ:ℂ}(na:a≠0)(nb:b≠0)(np:p≠0)
    (l u δ k n:ℕ)
    (D:(a^(l+δ)*b^u*p)^k=τ^n*(a^l*b^(u+δ)*q)^k):
    (a/b)^(δ*k)=τ^n*(q/p)^k:=by
  have L:a^(l+δ)*b^u*p=(a^l*b^u)*(a^δ*p):=by rw [pow_add];ring
  have U:a^l*b^(u+δ)*q=(a^l*b^u)*(b^δ*q):=by rw [pow_add];ring
  rw [L,U] at D
  have E:(a^l*b^u)^k*(a^δ*p)^k=(a^l*b^u)^k*(τ^n*(b^δ*q)^k):=by
    calc
      _=τ^n*((a^l*b^u)^k*(b^δ*q)^k):=by simpa only [mul_pow] using D
      _=_:=by ring
  have H:=mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero l na) (pow_ne_zero u nb))) E
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at H
  rw [div_pow,div_pow]
  field_simp [pow_ne_zero k np,pow_ne_zero (δ*k) nb]
  linear_combination H

theorem two_component_prod_partition {C:Type*}[Fintype C]
    {c d:C}(ne:c≠d)(H:∀v:C,v=c∨v=d)(f:C→ℂ):
    (∏v:C,f v)=f c*f d:=by
  have un:({c,d}:Finset C)=univ:=by
    apply eq_univ_of_forall
    intro i;simpa using H i
  rw [←un,prod_pair ne]

theorem component_representative_nonzero {Y:Flavors}{ξ η:J→ℂ}
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)(c:Component Y ξ η):
    vertexValue ξ η c.out≠0:=by
  cases h:c.out with
  | inl i=>exact nx i
  | inr j=>exact nz j

theorem actual_two_component_relative_amplitude_power
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c d:Component Y ξ η}(ne:c≠d)(H:∀v:Component Y ξ η,v=c∨v=d)
    (C:GeneralComponentCartanData Y ξ η c)(D:GeneralComponentCartanData Y ξ η d)
    (δ:ℕ)
    (Lc:(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card+δ)
    (Ud:(upperComponent Y ξ η d).card=(lowerComponent Y ξ η d).card+δ)
    {τ:ℂ}{k:ℕ}(det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    (vertexValue ξ η c.out/vertexValue ξ η d.out)^(δ*k)=
      τ^(Fintype.card J)*
        ((exponentValue Y C.upperExponent*exponentValue Y D.upperExponent)/
         (exponentValue Y C.lowerExponent*exponentValue Y D.lowerExponent))^k:=by
  let L:=fun v:Component Y ξ η=>∏i∈lowerComponent Y ξ η v,ξ i
  let U:=fun v:Component Y ξ η=>∏j∈upperComponent Y ξ η v,η j
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  have lpart:(∏i:J,ξ i)=L c*L d:=by
    rw [←X,←lower_component_product Y ξ η];exact two_component_prod_partition ne H L
  have upart:(∏j:J,η j)=U c*U d:=by
    rw [←Z,←upper_component_product Y ξ η];exact two_component_prod_partition ne H U
  have E:(vertexValue ξ η c.out^((upperComponent Y ξ η c).card+δ)*
      vertexValue ξ η d.out^(lowerComponent Y ξ η d).card*
      (exponentValue Y C.lowerExponent*exponentValue Y D.lowerExponent))^k=
    τ^(Fintype.card J)*(vertexValue ξ η c.out^(upperComponent Y ξ η c).card*
      vertexValue ξ η d.out^((lowerComponent Y ξ η d).card+δ)*
      (exponentValue Y C.upperExponent*exponentValue Y D.upperExponent))^k:=by
    rw [lpart,upart] at det
    dsimp only [L,U] at det
    rw [C.lowerProduct,D.lowerProduct,C.upperProduct,D.upperProduct,Lc,Ud] at det
    simpa only [mul_assoc,mul_left_comm,mul_comm] using det
  exact two_component_relative_power (component_representative_nonzero nx nz c)
    (component_representative_nonzero nx nz d)
    (mul_ne_zero (exponentValue_nonzero ny _) (exponentValue_nonzero ny _)) _ _ δ k _ E

#print axioms two_component_relative_power
#print axioms actual_two_component_relative_amplitude_power
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
