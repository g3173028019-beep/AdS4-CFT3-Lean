import AdS4CFT3.TwistedFlavorLevelTwoOriginalSigns
import AdS4CFT3.TwistedFlavorLevelTwoSpectralChart
/-! # Both spectral branches solve the original, non-cleared localization rows
Solving the symmetric moments alone is insufficient. Nonzero products,
Weyl separation, all four genuine matter denominators and the signs of
the four *unsquared* rational Bethe rows are recovered here. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

def discriminant (a A b B:ℂ):ℂ:=(a-A)^2+(b-B)^2-4
theorem oriented_discriminants {a A b B:ℂ}(s:Oriented a A b B):
    ((a=1 ∧ A= -1 ∧ b=1 ∧ B= -1) ∧ discriminant a A b B=4 ∧ (a-A)*(b-B)=4) ∨
    ((a-A+1)^2= -3 ∧ discriminant a A b B= -8 ∧ (a-A)*(b-B)=4):=by
  rcases oriented_fixed_or_two_branches s with f|f
  · rcases f with ⟨rfl,rfl,rfl,rfl⟩;left;norm_num [discriminant]
  · right;exact ⟨f.1,by unfold discriminant;rw [f.2.2.2.1];norm_num,f.2.2.1⟩

theorem oriented_all_edges {a A b B:ℂ}(s:Oriented a A b B):
    (∀i j:Fin 2, (pack a A b B (low i))^2+(pack a A b B (high j))^2≠0):=by
  obtain ⟨p,q,_⟩:=oriented_data s
  have nd:discriminant a A b B≠0:=by
    rcases oriented_discriminants s with f|f <;>rw [f.2.1] <;>norm_num
  have f:=actual_edge_product p q
  have alt:=actual_edge_product (mul_comm A a ▸ p) q
  have swap:(A-a)^2=(a-A)^2:=by ring
  rw [swap] at alt
  have P:(a^2+b^2)*(a^2+B^2)≠0:=f ▸ mul_ne_zero (pow_ne_zero _ s.a_ne) nd
  have Q:(A^2+b^2)*(A^2+B^2)≠0:=alt ▸ mul_ne_zero (pow_ne_zero _ s.A_ne) nd
  intro i j;fin_cases i <;>fin_cases j
  · exact left_ne_zero_of_mul P
  · exact right_ne_zero_of_mul P
  · exact left_ne_zero_of_mul Q
  · exact right_ne_zero_of_mul Q

theorem ratio_regular {a b:ℂ}(an:a≠0)(edge:a^2+b^2≠0):
    reg equalFlavors (b/a) ∧ a-I*b≠0 ∧ a+I*b≠0:=by
  have fact:(a-I*b)*(a+I*b)=a^2+b^2:=by linear_combination -b^2*I_sq
  have prod:(a-I*b)*(a+I*b)≠0:=fact ▸ edge
  have pn:=left_ne_zero_of_mul prod;have mn:=right_ne_zero_of_mul prod
  refine ⟨?_,pn,mn⟩
  have p:1-I*(b/a)=(a-I*b)/a:=by field_simp [an]
  have m:I-b/a=I*(a+I*b)/a:=by field_simp [an];linear_combination -b*I_sq
  have P:1-I*(b/a)≠0:=p ▸ div_ne_zero pn an
  have M:I-b/a≠0:=m ▸ div_ne_zero (mul_ne_zero I_ne_zero mn) an
  exact ⟨mul_ne_zero P P,mul_ne_zero M M⟩

theorem packing_regular {a A b B:ℂ}(s:Oriented a A b B):
    (∀u,pack a A b B u≠0) ∧ regularFour equalFlavors (pack a A b B):=by
  have nz(u:Cartan 2):pack a A b B u≠0:=by
    cases u with
    | inl i=>fin_cases i;exact s.a_ne;exact s.A_ne
    | inr j=>fin_cases j;exact s.b_ne;exact s.B_ne
  exact ⟨nz,fun i j=>(ratio_regular (nz (low i)) (oriented_all_edges s i j)).1⟩

theorem true_low_sign {a b B l:ℂ}(p:a+I*b≠0)(q:a+I*B≠0)(row:Row I l a (b*B) (b+B)):
    lowerSign a b B=l:=by
  have hp:=lower_half_row a b B p q
  unfold Row at row hp
  apply mul_right_cancel₀ (mul_ne_zero p q)
  have f:(a+I*b)*(a+I*B)=a^2+I*(b+B)*a-b*B:=by linear_combination b*B*I_sq
  rw [f];linear_combination row-hp

theorem true_high_sign {a A b u:ℂ}(p:a+I*b≠0)(q:A+I*b≠0)(row:Row (-I) u b (a*A) (a+A)):
    upperSign a A b=u:=by
  have hp:=upper_half_row a A b p q
  unfold Row at row hp
  apply mul_right_cancel₀ (mul_ne_zero p q)
  have f:(a+I*b)*(A+I*b)=a*A+I*(a+A)*b-b^2:=by linear_combination b^2*I_sq
  rw [f];linear_combination hp-row

theorem true_oriented_signs {a A b B:ℂ}(s:Oriented a A b B):
    lowerSign a b B=1 ∧ lowerSign A b B= -1 ∧ upperSign a A b=1 ∧ upperSign a A B= -1:=by
  have edge(i j:Fin 2):= (edge_domain ((packing_regular s).1 (low i)) ((packing_regular s).2 i j)).2.1
  exact ⟨true_low_sign (edge 0 0) (edge 0 1) s.lower,true_low_sign (edge 1 0) (edge 1 1) s.lower',
    true_high_sign (edge 0 0) (edge 1 0) s.upper,true_high_sign (edge 0 1) (edge 1 1) s.upper'⟩

theorem original_rows_of_oriented {a A b B:ℂ}(s:Oriented a A b B)(u:Cartan 2):
    fourRows 2 1 equalFlavors (pack a A b B) u=1:=by
  obtain ⟨nz,r⟩:=packing_regular s
  obtain ⟨l,L,h,H⟩:=true_oriented_signs s
  have f:=physical_squared_rows (pack a A b B) nz r
  cases u with
  | inl i=>fin_cases i
           · apply (f.1 0).trans;change (lowerSign a b B)^2=1;rw [l];norm_num
           · apply (f.1 1).trans;change (lowerSign A b B)^2=1;rw [L];norm_num
  | inr j=>fin_cases j
           · apply (f.2 0).trans;change (upperSign a A b)^2=1;rw [h];norm_num
           · apply (f.2 1).trans;change (upperSign a A B)^2=1;rw [H];norm_num

#print axioms true_oriented_signs
#print axioms original_rows_of_oriented
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
