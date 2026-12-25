import AdS4CFT3.TwistedABJMSimpleChiralPairLocalCoefficient
import AdS4CFT3.TwistedABJMUnitSquareReality
/-! # True simple chiral repeated-root phases for arbitrary exterior rank

The exact derivative of the original cleared row at a
repeated finite root retains every exterior link. If precisely
one zero and one pole meet the repeated row, the two singular
factors give −K in orientation (numerator flavor 2, pole
flavor 1). The rest of the exact row is the physical product
of ordinary matter factors. At a common radius and physical
unit balanced fugacities this exterior product is real and
nonzero, so the lower CS power z^k (or upper τ z^k) must
itself be real. No claim is made for multiple zero/pole links
on that repeated row or exterior matter singularities. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem erase_pair_complement_split {u v:J}(ne:u≠v):
    let W:Finset J:=univ\{u,v}
    univ.erase u=insert v W∧univ.erase v=insert u W∧
      v∉W∧u∉W∧Fintype.card J=W.card+2:=by
  dsimp only
  let W:Finset J:=univ\{u,v}
  have vu:v∉W:=by simp [W]
  have uu:u∉W:=by simp [W]
  have E:univ.erase u=insert v W:=by
    ext j
    by_cases Ju:j=u
    · subst j;simp [W,ne]
    · by_cases Jv:j=v
      · subst j;simp [W,ne.symm]
      · simp [W,Ju,Jv]
  have F:univ.erase v=insert u W:=by
    ext j
    by_cases Ju:j=u
    · subst j;simp [W,ne]
    · by_cases Jv:j=v
      · subst j;simp [W,ne.symm]
      · simp [W,Ju,Jv]
  have C:=card_erase_of_mem (mem_univ u)
  rw [E,card_insert_of_notMem vu,card_univ] at C
  change (univ\{u,v}:Finset J).card+1=Fintype.card J-1 at C
  have n:0<Fintype.card J:=Fintype.card_pos_iff.mpr ⟨u⟩
  exact ⟨E,F,vu,uu,by omega⟩

theorem homogeneous_factor_product (Y:Flavors)(x y:J→ℂ)(W:Finset J):
    (∏j∈W,homogeneousLink Y (x j) (y j))=
      (Y 0*Y 1)^W.card*(∏j∈W,edgeNum Y (x j) (y j))/(∏j∈W,edgeDen Y (x j) (y j)):=by
  simp [homogeneousLink,prod_mul_distrib,prod_div_distrib,←mul_div_assoc]

theorem repeated_lower_simple_pair_actual_K
    {Y:Flavors}(R:SquareFlavorRegular Y){k:ℕ}{η:J→ℂ}{z:ℂ}(nz:z≠0)
    {u v:J}(ne:u≠v)(A:z=Y 2*η u)(D:Y 1*z=η v)
    (H:∀j∈(univ\{u,v}:Finset J),regularEdge Y z (η j))
    (S:(lowerRowPolynomial k Y η).derivative.eval z=0):
    z^k*(-squareFlavorK Y)*(∏j∈(univ\{u,v}:Finset J),matter Y (η j/z))=1:=by
  let W:Finset J:=univ\{u,v}
  obtain ⟨E,F,vu,uu,C⟩:=erase_pair_complement_split ne
  have T:=repeated_chiral_lower_row_actual_slope A D S
  rw [E,F,prod_insert vu,prod_insert uu,C,pow_add] at T
  obtain ⟨den,coef⟩:=lower_simple_pair_coefficient R nz A D
  have L:z^k*(Y 0*Y 1)^W.card*lowerPairNumerator Y z (η u) (η v)*
      (∏j∈W,edgeNum Y z (η j))=
        lowerPairDenominator Y z (η u) (η v)*(∏j∈W,edgeDen Y z (η j)):=by
    unfold lowerPairNumerator lowerPairDenominator
    linear_combination T
  rw [coef] at L
  have C':z^k*(-squareFlavorK Y)*((Y 0*Y 1)^W.card*(∏j∈W,edgeNum Y z (η j)))=
      ∏j∈W,edgeDen Y z (η j):=by
    apply mul_left_cancel₀ den
    linear_combination L
  have nd:(∏j∈W,edgeDen Y z (η j))≠0:=prod_ne_zero_iff.mpr (fun j hj=>(H j hj).2)
  change z^k*(-squareFlavorK Y)*(∏j∈W,matter Y (η j/z))=1
  simp_rw [←homogeneousLink_is_actual Y nz]
  rw [homogeneous_factor_product Y (fun _=>z) η W,←mul_div_assoc]
  exact (div_eq_iff nd).mpr (by simpa using C')

theorem repeated_upper_simple_pair_actual_K
    {Y:Flavors}(R:SquareFlavorRegular Y){k:ℕ}{τ:ℂ}{ξ:J→ℂ}{z:ℂ}(nz:z≠0)
    (nx:∀i,ξ i≠0){u v:J}(ne:u≠v)(A:ξ u=Y 2*z)(D:Y 1*ξ v=z)
    (H:∀i∈(univ\{u,v}:Finset J),regularEdge Y (ξ i) z)
    (S:(upperRowPolynomial k τ Y ξ).derivative.eval z=0):
    τ*z^k*(-squareFlavorK Y)*(∏i∈(univ\{u,v}:Finset J),matter Y (z/ξ i))=1:=by
  let W:Finset J:=univ\{u,v}
  obtain ⟨E,F,vu,uu,C⟩:=erase_pair_complement_split ne
  have T:=repeated_chiral_upper_row_actual_slope A D S
  rw [E,F,prod_insert vu,prod_insert uu,C,pow_add] at T
  obtain ⟨den,coef⟩:=upper_simple_pair_coefficient R nz A D
  have L:τ*z^k*(Y 0*Y 1)^W.card*upperPairNumerator Y z (ξ u) (ξ v)*
      (∏j∈W,edgeNum Y (ξ j) z)=
        upperPairDenominator Y z (ξ u) (ξ v)*(∏j∈W,edgeDen Y (ξ j) z):=by
    unfold upperPairNumerator upperPairDenominator
    linear_combination T
  rw [coef] at L
  have C':τ*z^k*(-squareFlavorK Y)*((Y 0*Y 1)^W.card*(∏j∈W,edgeNum Y (ξ j) z))=
      ∏j∈W,edgeDen Y (ξ j) z:=by
    apply mul_left_cancel₀ den
    linear_combination L
  have nd:(∏j∈W,edgeDen Y (ξ j) z)≠0:=prod_ne_zero_iff.mpr (fun j hj=>(H j hj).2)
  change τ*z^k*(-squareFlavorK Y)*(∏j∈W,matter Y (z/ξ j))=1
  simp_rw [←homogeneousLink_is_actual Y (nx _)]
  rw [homogeneous_factor_product Y ξ (fun _=>z) W,←mul_div_assoc]
  exact (div_eq_iff nd).mpr (by simpa using C')

theorem regular_homogeneous_ratio {Y:Flavors}{x y:ℂ}(nx:x≠0)(H:regularEdge Y x y):
    regular Y (y/x):=by
  unfold regular numerator denominator
  have L:∀a:ℂ,1-a*(y/x)=(x-a*y)/x:=fun a=>by field_simp
  have U:∀a:ℂ,a-y/x=(a*x-y)/x:=fun a=>by field_simp
  simp_rw [L,U]
  exact ⟨mul_ne_zero (div_ne_zero (left_ne_zero_of_mul H.1) nx) (div_ne_zero (right_ne_zero_of_mul H.1) nx),
    mul_ne_zero (div_ne_zero (left_ne_zero_of_mul H.2) nx) (div_ne_zero (right_ne_zero_of_mul H.2) nx)⟩

theorem repeated_lower_simple_pair_common_radius_phase
    {Y:Flavors}(R:SquareFlavorRegular Y)(UY:∀a,‖Y a‖=1)
    {k:ℕ}{η:J→ℂ}{z:ℂ}(nz:z≠0)(ρ:∀j,‖η j‖=‖z‖)
    {u v:J}(ne:u≠v)(A:z=Y 2*η u)(D:Y 1*z=η v)
    (H:∀j∈(univ\{u,v}:Finset J),regularEdge Y z (η j))
    (S:(lowerRowPolynomial k Y η).derivative.eval z=0):conj (z^k)=z^k:=by
  let W:Finset J:=univ\{u,v}
  have RR:∀j∈W,regular Y (η j/z):=fun j hj=>regular_homogeneous_ratio nz (H j hj)
  have M:∀j∈W,conj (matter Y (η j/z))=matter Y (η j/z):=by
    intro j hj
    apply actual_unit_matter_conj UY R.balanced _ (RR j hj)
    rw [norm_div,ρ j,div_self (norm_ne_zero_iff.mpr nz)]
  have P:conj (∏j∈W,matter Y (η j/z))=∏j∈W,matter Y (η j/z):=by
    rw [map_prod];exact prod_congr rfl M
  have PN:(∏j∈W,matter Y (η j/z))≠0:=prod_ne_zero_iff.mpr (fun j hj=>torus_matter_nz _ _ (RR j hj) R.ny)
  exact real_product_phase (neg_ne_zero.mpr (squareFlavorK_nonzero R)) PN
    (by rw [map_neg,squareFlavorK_unit_conj UY R]) P (map_one _)
    (repeated_lower_simple_pair_actual_K R nz ne A D H S)

theorem repeated_upper_simple_pair_common_radius_phase
    {Y:Flavors}(R:SquareFlavorRegular Y)(UY:∀a,‖Y a‖=1)
    {k:ℕ}{τ:ℂ}{ξ:J→ℂ}{z:ℂ}(nz:z≠0)(nx:∀i,ξ i≠0)(ρ:∀i,‖ξ i‖=‖z‖)
    {u v:J}(ne:u≠v)(A:ξ u=Y 2*z)(D:Y 1*ξ v=z)
    (H:∀i∈(univ\{u,v}:Finset J),regularEdge Y (ξ i) z)
    (S:(upperRowPolynomial k τ Y ξ).derivative.eval z=0):
    conj (τ*z^k)=τ*z^k:=by
  let W:Finset J:=univ\{u,v}
  have RR:∀i∈W,regular Y (z/ξ i):=fun i hi=>regular_homogeneous_ratio (nx i) (H i hi)
  have M:∀i∈W,conj (matter Y (z/ξ i))=matter Y (z/ξ i):=by
    intro i hi
    apply actual_unit_matter_conj UY R.balanced _ (RR i hi)
    rw [norm_div,ρ i,div_self (norm_ne_zero_iff.mpr nz)]
  have P:conj (∏i∈W,matter Y (z/ξ i))=∏i∈W,matter Y (z/ξ i):=by
    rw [map_prod];exact prod_congr rfl M
  have PN:(∏i∈W,matter Y (z/ξ i))≠0:=prod_ne_zero_iff.mpr (fun i hi=>torus_matter_nz _ _ (RR i hi) R.ny)
  exact real_product_phase (neg_ne_zero.mpr (squareFlavorK_nonzero R)) PN
    (by rw [map_neg,squareFlavorK_unit_conj UY R]) P (map_one _)
    (repeated_upper_simple_pair_actual_K R nz nx ne A D H S)

#print axioms repeated_lower_simple_pair_actual_K
#print axioms repeated_upper_simple_pair_actual_K
#print axioms repeated_lower_simple_pair_common_radius_phase
#print axioms repeated_upper_simple_pair_common_radius_phase
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
