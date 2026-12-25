import AdS4CFT3.TwistedABJMClosedSquareFlavorSimplification
/-! # Exact real matter ratio and real cyclic residue on the unit circle
For balanced physical unit-modulus chemical parameters and a
unit-modulus regular ratio, the actual normalized four-flavor
matter factor equals its complex conjugate. The balanced square
flavor factor K also equals its conjugate. This follows from
the exact balanced product, not a choice of logarithm branch.
These reality statements turn the conditions on a simultaneous
Weyl/chiral repeated-root square into sharp phase obstructions. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem unit_chemical_ne_zero {Y:Flavors}(U:∀a,‖Y a‖=1):∀a,Y a≠0:=by
  intro a H;have E:=U a;rw [H,norm_zero] at E;exact zero_ne_one E

theorem actual_unit_matter_conj {Y:Flavors}(U:∀a,‖Y a‖=1)(Bal:balanced Y)
    {r:ℂ}(ur:‖r‖=1)(R:regular Y r):conj (matter Y r)=matter Y r:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have ny:=unit_chemical_ne_zero U
  have nr:r≠0:=by intro E;rw [E,norm_zero] at ur;exact zero_ne_one ur
  have B:a*b*c*d=1:=by simpa [balanced,Fin.prod_univ_four,a,b,c,d] using Bal
  have H(i:Fin 4):conj (Y i)=(Y i)⁻¹:=(Complex.inv_eq_conj (U i)).symm
  have Hr:conj r=r⁻¹:=(Complex.inv_eq_conj ur).symm
  unfold matter numerator denominator
  simp only [map_mul,map_div₀,map_sub,map_one,H,Hr]
  change (a⁻¹*b⁻¹)*((1-c⁻¹*r⁻¹)*(1-d⁻¹*r⁻¹)/((a⁻¹-r⁻¹)*(b⁻¹-r⁻¹)))=
    a*b*((1-c*r)*(1-d*r)/((a-r)*(b-r)))
  have E:1-c⁻¹*r⁻¹=-(1-c*r)/(c*r):=by field_simp [ny 2,nr,c] <;>ring
  have F:1-d⁻¹*r⁻¹=-(1-d*r)/(d*r):=by field_simp [ny 3,nr,d] <;>ring
  have G:a⁻¹-r⁻¹=-(a-r)/(a*r):=by field_simp [ny 0,nr,a] <;>ring
  have J:b⁻¹-r⁻¹=-(b-r)/(b*r):=by field_simp [ny 1,nr,b] <;>ring
  rw [E,F,G,J]
  have den:(a-r)*(b-r)≠0:=R.2
  field_simp [ny 0,ny 1,ny 2,ny 3,nr,left_ne_zero_of_mul den,right_ne_zero_of_mul den,a,b,c,d]
  linear_combination -(1-Y 2*r)*(1-Y 3*r)*B

theorem squareFlavorK_unit_conj {Y:Flavors}(U:∀a,‖Y a‖=1)
    (R:SquareFlavorRegular Y):conj (squareFlavorK Y)=squareFlavorK Y:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have B:a*b*c*d=1:=by simpa [balanced,Fin.prod_univ_four,a,b,c,d] using R.balanced
  have H(i:Fin 4):conj (Y i)=(Y i)⁻¹:=(Complex.inv_eq_conj (U i)).symm
  unfold squareFlavorK
  simp only [map_mul,map_div₀,map_sub,H]
  change a⁻¹*b⁻¹*(c⁻¹-d⁻¹)/(a⁻¹-b⁻¹)=a*b*(c-d)/(a-b)
  have E:c⁻¹-d⁻¹=-(c-d)/(c*d):=by field_simp [R.ny 2,R.ny 3,c,d] <;>ring
  have F:a⁻¹-b⁻¹=-(a-b)/(a*b):=by field_simp [R.ny 0,R.ny 1,a,b] <;>ring
  rw [E,F]
  field_simp [R.ny 0,R.ny 1,R.ny 2,R.ny 3,sub_ne_zero.mpr R.lowerPair,a,b,c,d]
  linear_combination -(Y 2-Y 3)*B

theorem real_product_phase {p a b c:ℂ}(na:a≠0)(nb:b≠0)
    (A:conj a=a)(B:conj b=b)(C:conj c=c)(E:p*a*b=c):
    conj p=p:=by
  have H:=congrArg conj E
  simp only [map_mul,A,B,C] at H
  exact mul_right_cancel₀ na (mul_right_cancel₀ nb (H.trans E.symm))

theorem unit_real_phase_square {p:ℂ}(U:‖p‖=1)(R:conj p=p):p^2=1:=by
  have E:p*p⁻¹=1:=by
    have n:p≠0:=by intro H;rw [H,norm_zero] at U;exact zero_ne_one U
    exact mul_inv_cancel₀ n
  rw [Complex.inv_eq_conj U,R] at E
  simpa only [pow_two] using E

#print axioms actual_unit_matter_conj
#print axioms squareFlavorK_unit_conj
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
