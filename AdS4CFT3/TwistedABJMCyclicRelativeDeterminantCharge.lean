import AdS4CFT3.TwistedABJMCyclicWeylVacuumBijection
/-! # Relative determinant label of genuine d-cyclic Weyl spectra

The original unordered center-fixed rows descend exactly to
the power quotient at level κ when k=dκ. The product of every
d-point lift fibre is its powered base eigenvalue times the
same product of roots-of-unity phases. With equal node ranks
those common factors cancel in the relative determinant.
Consequently the normalized original charge D=a^N det(y)/det(x),
a^k=τ, satisfies D^κ=1, not just D^k=1. This is a genuine
restriction on the charge label of cyclic competing vacua;
it does not require quotient handle nondegeneracy. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Complex Finset
variable {d κ:ℕ}{ω a τ:ℂ}{Y:Flavors}

def unorderedRelativeDeterminant(U V:Finset ℂ):ℂ:=(∏y∈V,y)/(∏x∈U,x)

theorem unordered_lift_node_product(h:IsPrimitiveRoot ω d)(hd:0<d)(U:Finset ℂ)(nz:noZero U):
    (∏x∈allLifts ω d hd U,x)=(∏s:Fin d,ω^s.val)^U.card*(∏u∈U,u):=by
  let e:=Equiv.ofBijective (labelledUpper h hd nz) (labels_bijective h hd nz)
  have Q:=e.prod_comp (fun z:allLifts ω d hd U=>z.val)
  change (∏p:U×Fin d,sheet ω p.2 (nthChoice d hd p.1.val))=
    ∏z:allLifts ω d hd U,z.val at Q
  rw [←Finset.prod_coe_sort,←Q,Fintype.prod_prod_type]
  have E(u:U):(∏s:Fin d,sheet ω s (nthChoice d hd u.val))=
    (∏s:Fin d,ω^s.val)*u.val:=by
    simp only [sheet,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,nth_valid]
  simp_rw [E]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]
  exact congrArg ((∏s:Fin d,ω^s.val)^U.card*·) (Finset.prod_coe_sort U (fun u:ℂ=>u))

theorem unordered_lift_relative_determinant(h:IsPrimitiveRoot ω d)(hd:0<d)(U V:Finset ℂ)
    (nu:noZero U)(nv:noZero V)(E:U.card=V.card):
    unorderedRelativeDeterminant (allLifts ω d hd U) (allLifts ω d hd V)=unorderedRelativeDeterminant U V:=by
  unfold unorderedRelativeDeterminant
  rw [unordered_lift_node_product h hd U nu,unordered_lift_node_product h hd V nv,E]
  have Q:(∏s:Fin d,ω^s.val)≠0:=prod_ne_zero_iff.mpr fun s _=>pow_ne_zero _ (h.ne_zero hd.ne')
  exact mul_div_mul_left _ _ (pow_ne_zero _ Q)

theorem unordered_actual_determinant_row_product {k:ℕ}{U V:Finset ℂ}
    (S:setRows k τ Y U V)(nu:noZero U):
    τ^V.card*unorderedRelativeDeterminant U V^k=1:=by
  have L:(∏x∈U,x^k*(∏y∈V,matter Y (y/x)))=1:=by
    calc
      _=∏x∈U,(1:ℂ):=prod_congr rfl S.1
      _=1:=by simp
  have H:(∏y∈V,τ*(y^k*(∏x∈U,matter Y (y/x))))=1:=by
    calc
      _=∏y∈V,(1:ℂ):=prod_congr rfl S.2
      _=1:=by simp
  simp only [prod_mul_distrib,prod_const] at L H
  have E:(∏y∈V,∏x∈U,matter Y (y/x))=(∏x∈U,∏y∈V,matter Y (y/x)):=(prod_comm).symm
  rw [E,←mul_assoc] at H
  have nz:(∏x∈U,∏y∈V,matter Y (y/x))≠0:=by
    intro Z
    rw [Z,mul_zero] at L
    exact zero_ne_one L
  have Q:(∏x∈U,x^k)=τ^V.card*(∏y∈V,y^k):=mul_right_cancel₀ nz (L.trans H.symm)
  have X:(∏x∈U,x)≠0:=prod_ne_zero_iff.mpr nu
  unfold unorderedRelativeDeterminant
  rw [div_pow,←prod_pow,←prod_pow,←mul_div_assoc,←Q,div_self (prod_ne_zero_iff.mpr fun x hx=>pow_ne_zero _ (nu x hx))]

theorem actual_cyclic_unordered_charge_lower_order (h:IsPrimitiveRoot ω d)(hd:0<d)
    (A:a^(d*κ)=τ)(U V:Finset ℂ)(U0:noZero U)(V0:noZero V)
    (UC:rotationClosed ω U)(VC:rotationClosed ω V)(E:U.card=V.card)
    (S:setRows (d*κ) τ Y U V):
    (a^U.card*unorderedRelativeDeterminant U V)^κ=1:=by
  let U':=imageBelow d U
  let V':=imageBelow d V
  have nu:noZero U':=noZero_down U0
  have nv:noZero V':=noZero_down V0
  have EU:allLifts ω d hd U'=U:=exact_lower_upper h hd U0 UC
  have EV:allLifts ω d hd V'=V:=exact_lower_upper h hd V0 VC
  have NU:U.card=U'.card*d:=exact_spectrum_rank h hd U0 UC
  have NV:V.card=V'.card*d:=exact_spectrum_rank h hd V0 VC
  have M:U'.card=V'.card:=by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [←NU,←NV,E]
  have R:setRows κ τ (powered d Y) U' V':=
    (classified_set_rows h hd κ τ Y U' V' nu nv).mp (by rw [EU,EV];exact S)
  have D:unorderedRelativeDeterminant U V=unorderedRelativeDeterminant U' V':=by
    rw [←EU,←EV,unordered_lift_relative_determinant h hd U' V' nu nv M]
  have Q:=unordered_actual_determinant_row_product R nu
  rw [←M] at Q
  rw [D,mul_pow,←pow_mul,NU,Nat.mul_assoc,Nat.mul_comm U'.card (d*κ),pow_mul,A,Q]

#print axioms unordered_lift_relative_determinant
#print axioms actual_cyclic_unordered_charge_lower_order
end AdS4CFT3.Twisted.CyclicSector
