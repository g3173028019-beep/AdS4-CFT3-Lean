import AdS4CFT3.TwistedFlavorLevelTwoRegularPacking
/-! # Signed ordinary-Jacobian weights of every equal-flavor N=k=2 Weyl branch
The fixed and free Jacobians actually have opposite determinant signs,
−48 versus +48. Keeping the Weyl and matter measures yields distinct
positive handles: 2304 and 36864. No modulus replacement is made. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover Matrix
open AdS4CFT3.Twisted.FaedoSphere

private theorem entry_opposite {a A b B:ℂ}(products:a*A=b*B)(p:a^2+b^2≠0)(q:A^2+B^2≠0):
    entry A B=entry a b:=by
  have h:A*B/(A^2+B^2)=a*b/(a^2+b^2):=(div_eq_div_iff q p).mpr (by
    linear_combination (a*B-A*b)*products)
  calc _=(-4*I)*(A*B/(A^2+B^2)):=by unfold entry;ring
       _=_:=by rw [h];unfold entry;ring

theorem oriented_jacobian {a A b B:ℂ}(s:Oriented a A b B):
    (ordinaryFour 2 1 equalFlavors (pack a A b B)).det=16*(1-16/discriminant a A b B):=by
  obtain ⟨p,q,_⟩:=oriented_data s
  have same:=p.trans q.symm
  let z:=pack a A b B
  have R:=packing_regular s
  have n(i j:Fin 2):=oriented_all_edges s i j
  have g(i j:Fin 2):pairScore equalFlavors z i j=entry (z (low i)) (z (high j)):=
    (match_scattering (R.1 _) (edge_domain (R.1 _) (R.2 i j)).1 (edge_domain (R.1 _) (R.2 i j)).2.1).2
  have dia:entry A B=entry a b:=entry_opposite same (n 0 0) (n 1 1)
  have cro:entry A b=entry a B:=entry_opposite (by rw [mul_comm B b];exact same) (n 0 1) (n 1 0)
  have both:entry a b*entry a B=16/discriminant a A b B:=by
    unfold entry;rw [div_mul_div_comm,actual_edge_product p q]
    have num:(-4*I*a*b)*(-4*I*a*B)=16*a^2:=by
      calc _=16*I^2*a^2*(b*B):=by ring
           _=_:=by rw [I_sq,q];ring
    rw [num];change 16*a^2/(a^2*discriminant a A b B)=_
    rw [mul_comm (a^2),mul_div_mul_right _ _ (pow_ne_zero 2 s.a_ne)]
  change (ordinaryFour 2 1 equalFlavors z).det=_
  rw [on_solution_jac (original_rows_of_oriented s),RelativeCartan.two_color_handle,g,g,g,g]
  change (2:ℂ)^2*((2:ℂ)^2-(entry a b+entry A B)*(entry a B+entry A b))=_
  rw [dia,cro];linear_combination (norm:=ring_nf) -16*both

private theorem vand_negative {a A:ℂ}(an:a≠0)(An:A≠0)(p:a*A= -1):
    (1-A/a)*(1-a/A)=(a-A)^2:=by
  have r:(a*A)*((1-A/a)*(1-a/A))= -(a-A)^2:=by field_simp [an,An];ring
  rw [p,neg_one_mul] at r;exact neg_inj.mp r

theorem oriented_denominator {a A b B:ℂ}(s:Oriented a A b B):denominator (pack a A b B)=(a-A)^2*(b-B)^2:=by
  obtain ⟨p,q,_⟩:=oriented_data s
  have L:=vand_negative s.a_ne s.A_ne p
  have H:=vand_negative s.b_ne s.B_ne q
  have prod:denominator (pack a A b B)=((a*A)*(b*B))^2*((1-A/a)*(1-a/A))*((1-B/b)*(1-b/B)):=by
    simp [denominator,cartanAt,vectorAt,Fin.prod_univ_two,pack,low,high];ring
  rw [prod,L,H,p,q];ring

private theorem chiral_four (x y:ℂ):(y-I*x)*(y-I*x)*(x-I*y)*(x-I*y)= -(x^2+y^2)^2:=by
  have e:(y-I*x)*(x-I*y)= -I*(x^2+y^2):=by linear_combination x*y*I_sq
  calc _=((y-I*x)*(x-I*y))^2:=by ring
       _=_:=by rw [e,mul_pow,neg_sq,I_sq];ring

theorem oriented_measure {a A b B:ℂ}(s:Oriented a A b B):
    (∏i:Fin 2,∏j:Fin 2,fourMatter equalFlavors (pack a A b B) i j)=(discriminant a A b B)^4:=by
  obtain ⟨p,q,_⟩:=oriented_data s
  have l:=actual_edge_product p q
  have h:=actual_edge_product (mul_comm A a ▸ p) q
  rw [show (A-a)^2=(a-A)^2 by ring] at h
  have prod:(a^2+b^2)*(a^2+B^2)*((A^2+b^2)*(A^2+B^2))=(discriminant a A b B)^2:=by
    rw [l,h];change a^2*discriminant _ _ _ _*(A^2*discriminant _ _ _ _)=(discriminant _ _ _ _)^2
    calc _=(a*A)^2*(discriminant a A b B)^2:=by ring
         _=_:=by rw [p];ring
  simp only [Fin.prod_univ_two]
  change ((b-I*a)*(b-I*a)*(a-I*b)*(a-I*b)*((B-I*a)*(B-I*a)*(a-I*B)*(a-I*B)))*
    ((b-I*A)*(b-I*A)*(A-I*b)*(A-I*b)*((B-I*A)*(B-I*A)*(A-I*B)*(A-I*B)))=_
  rw [chiral_four,chiral_four,chiral_four,chiral_four]
  calc _=((a^2+b^2)*(a^2+B^2)*((A^2+b^2)*(A^2+B^2)))^2:=by ring
       _=_:=by rw [prod];ring

theorem oriented_weight {a A b B:ℂ}(s:Oriented a A b B):
    (discriminant a A b B=4 ∧ (ordinaryFour 2 1 equalFlavors (pack a A b B)).det= -48 ∧
      fourHandle 2 1 equalFlavors (pack a A b B)=2304) ∨
    (discriminant a A b B= -8 ∧ (ordinaryFour 2 1 equalFlavors (pack a A b B)).det=48 ∧
      fourHandle 2 1 equalFlavors (pack a A b B)=36864):=by
  have general:fourHandle 2 1 equalFlavors (pack a A b B)=
      (16*(1-16/discriminant a A b B))^2*(discriminant a A b B)^4/((a-A)*(b-B))^4:=by
    rw [fourHandle,oriented_jacobian s,oriented_measure s,oriented_denominator s];norm_num;ring
  rcases oriented_discriminants s with f|f
  · left;refine ⟨f.2.1,?_,?_⟩
    · rw [oriented_jacobian s,f.2.1];norm_num
    · rw [general,f.2.1,f.2.2];norm_num
  · right;refine ⟨f.2.1,?_,?_⟩
    · rw [oriented_jacobian s,f.2.1];norm_num
    · rw [general,f.2.1,f.2.2];norm_num

#print axioms oriented_jacobian
#print axioms oriented_weight
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
