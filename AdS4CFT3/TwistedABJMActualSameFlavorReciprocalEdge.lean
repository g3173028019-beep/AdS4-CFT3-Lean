import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
import AdS4CFT3.TwistedABJMPhysicalEdgeReflection
import AdS4CFT3.TwistedABJMCyclicMatterMeasure
/-! A genuine SAME-flavor reciprocal symmetry for arbitrary balanced
nonzero fugacities, no complementary-pair restriction. Put K=Y0 Y1.
Actual M(K/r)=M(r), actual tangent η(K/r)=−η(r). The normalized
universal chiral pair factor also stays equal, rather than flipping
its sign. This is the microscopic reason a node-exchange symmetry
at its matching topological source cannot supply opposite weights. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def actualSameFlavorPairProduct(Y:Flavors):ℂ:=Y 0*Y 1

theorem actual_same_flavor_balance_product {Y:Flavors}(B:balanced Y):
    actualSameFlavorPairProduct Y*Y 2*Y 3=1:=by
  simpa [actualSameFlavorPairProduct,balanced,Fin.prod_univ_four,mul_assoc] using B

theorem actual_same_flavor_reciprocal_num (Y:Flavors)(B:balanced Y){r:ℂ}(nr:r≠0):
    numerator Y (actualSameFlavorPairProduct Y/r)=actualSameFlavorPairProduct Y/r^2*numerator Y r:=by
  let K:=actualSameFlavorPairProduct Y
  have E:K*Y 2*Y 3=1:=actual_same_flavor_balance_product B
  change (1-Y 2*(K/r))*(1-Y 3*(K/r))=K/r^2*((1-Y 2*r)*(1-Y 3*r))
  field_simp [nr]
  linear_combination (K-r^2)*E

theorem actual_same_flavor_reciprocal_den (Y:Flavors){r:ℂ}(nr:r≠0):
    denominator Y (actualSameFlavorPairProduct Y/r)=actualSameFlavorPairProduct Y/r^2*denominator Y r:=by
  unfold denominator actualSameFlavorPairProduct
  field_simp [nr] <;>ring

theorem actual_same_flavor_reciprocal_regular (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y){r:ℂ}(nr:r≠0)(R:regular Y r):
    regular Y (actualSameFlavorPairProduct Y/r):=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  unfold regular
  rw [actual_same_flavor_reciprocal_num Y B nr,actual_same_flavor_reciprocal_den Y nr]
  exact ⟨mul_ne_zero (div_ne_zero K (pow_ne_zero _ nr)) R.1,mul_ne_zero (div_ne_zero K (pow_ne_zero _ nr)) R.2⟩

theorem actual_same_flavor_reciprocal_matter (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y){r:ℂ}(nr:r≠0):
    matter Y (actualSameFlavorPairProduct Y/r)=matter Y r:=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  unfold matter
  rw [actual_same_flavor_reciprocal_num Y B nr,actual_same_flavor_reciprocal_den Y nr,
    mul_div_mul_left _ _ (div_ne_zero K (pow_ne_zero _ nr))]

theorem actual_same_flavor_reciprocal_letters (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y){r:ℂ}(nr:r≠0):
    normalizedLetter Y (actualSameFlavorPairProduct Y/r) 0=(normalizedLetter Y r 1)⁻¹∧
    normalizedLetter Y (actualSameFlavorPairProduct Y/r) 1=(normalizedLetter Y r 0)⁻¹∧
    normalizedLetter Y (actualSameFlavorPairProduct Y/r) 2=(normalizedLetter Y r 3)⁻¹∧
    normalizedLetter Y (actualSameFlavorPairProduct Y/r) 3=(normalizedLetter Y r 2)⁻¹:=by
  have E:=actual_same_flavor_balance_product B
  unfold actualSameFlavorPairProduct at E
  refine ⟨?_,?_,?_,?_⟩
  · change (Y 0*Y 1/r)/Y 0=(r/Y 1)⁻¹
    field_simp [nr,ny 0,ny 1]
  · change (Y 0*Y 1/r)/Y 1=(r/Y 0)⁻¹
    field_simp [nr,ny 0,ny 1]
  · change Y 2*(Y 0*Y 1/r)=(Y 3*r)⁻¹
    field_simp [nr,ny 3]
    linear_combination E
  · change Y 3*(Y 0*Y 1/r)=(Y 2*r)⁻¹
    field_simp [nr,ny 2]
    linear_combination E

theorem actual_same_flavor_reciprocal_tangent (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y){r:ℂ}(nr:r≠0)(R:regular Y r):
    tangentEdge Y (actualSameFlavorPairProduct Y/r)= -tangentEdge Y r:=by
  have ln(a:Fin 4):normalizedLetter Y r a≠0:=by fin_cases a <;>simp [normalizedLetter,nr,ny,div_ne_zero,mul_ne_zero]
  have ls(a:Fin 4):normalizedLetter Y r a≠1:=fun E=>actual_normalized_matter_factor_nonzero Y r ny R a (by simp [normalizedMatterFactor,E])
  obtain ⟨A,B',C,D⟩:=actual_same_flavor_reciprocal_letters Y ny B nr
  rw [actual_slope_orientations Y _ (actual_same_flavor_reciprocal_regular Y ny B nr R) ny,
    actual_slope_orientations Y _ R ny]
  simp only [fourSlope,orientationDifference,A,B',C,D,inverse_chiral_slope _ (ln _) (ls _)]
  ring

theorem actual_same_flavor_reciprocal_chiral (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y)(c x y:ℂ):
    fourChirals Y (c*y) (actualSameFlavorPairProduct Y*c*x)=
      (actualSameFlavorPairProduct Y*c^2)^2*fourChirals Y x y:=by
  let K:=actualSameFlavorPairProduct Y
  have E:K*Y 2*Y 3=1:=actual_same_flavor_balance_product B
  have M2:Y 2*K=1/Y 3:=by apply (eq_div_iff (ny 3)).mpr;linear_combination E
  have M3:Y 3*K=1/Y 2:=by apply (eq_div_iff (ny 2)).mpr;linear_combination E
  have L0:K*c*x-Y 0*(c*y)= -c*Y 0*(y-Y 1*x):=by unfold K actualSameFlavorPairProduct;ring
  have L1:K*c*x-Y 1*(c*y)= -c*Y 1*(y-Y 0*x):=by unfold K actualSameFlavorPairProduct;ring
  have U2:c*y-Y 2*(K*c*x)=(-c/Y 3)*(x-Y 3*y):=by
    rw [show Y 2*(K*c*x)=(Y 2*K)*c*x by ring,M2];field_simp [ny 3] <;>ring
  have U3:c*y-Y 3*(K*c*x)=(-c/Y 2)*(x-Y 2*y):=by
    rw [show Y 3*(K*c*x)=(Y 3*K)*c*x by ring,M3];field_simp [ny 2] <;>ring
  unfold fourChirals
  change (K*c*x-Y 0*(c*y))*(K*c*x-Y 1*(c*y))*(c*y-Y 2*(K*c*x))*(c*y-Y 3*(K*c*x))=_
  rw [L0,L1,U2,U3]
  have H:1/(Y 2*Y 3)=K:=by apply (div_eq_iff (mul_ne_zero (ny 2) (ny 3))).mpr;linear_combination -E
  calc _=K*c^4*(1/(Y 2*Y 3))*((y-Y 0*x)*(y-Y 1*x)*(x-Y 2*y)*(x-Y 3*y)):=by
        unfold K actualSameFlavorPairProduct;field_simp [ny 2,ny 3] <;>ring
       _=_:=by rw [H];ring

#print axioms actual_same_flavor_reciprocal_matter
#print axioms actual_same_flavor_reciprocal_tangent
#print axioms actual_same_flavor_reciprocal_chiral
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
