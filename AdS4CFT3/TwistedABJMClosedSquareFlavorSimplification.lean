import AdS4CFT3.TwistedABJMClosedSquareBoundaryData
/-! # A single exact flavor factor for an isolated balanced chiral square
For distinct flavors within the two chirality doublets and no
zero-pole coincidence, the balanced superpotential condition
makes the two internal residue products at the lower nodes
equal −K and those at the upper nodes equal +K, where
K=Y₀Y₁(Y₂−Y₃)/(Y₀−Y₁).
Thus all actual four compressed row coefficients reduce to
this one common flavor factor times their Chern-Simons
powers and genuine exterior matter products. This is a
particularly useful physical simplification of the cyclic
constraint at arbitrary finite rank. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

def zeroSquareResidue(a b c d:ℂ):ℂ:=
  (1-d*c⁻¹)/((1-c⁻¹/a)*(1-c⁻¹/b))
def poleSquareResidue(a b c d:ℂ):ℂ:=
  ((1-c*a)*(1-d*a))/(1-a/b)

theorem zero_square_residue_fraction(a b c d:ℂ)(na:a≠0)(nb:b≠0)(nc:c≠0):
    zeroSquareResidue a b c d=(a*b*c*(c-d))/((a*c-1)*(b*c-1)):=by
  have E:1-d*c⁻¹=(c-d)/c:=by field_simp [nc]
  have F:1-c⁻¹/a=(a*c-1)/(a*c):=by field_simp [na,nc] <;>ring
  have G:1-c⁻¹/b=(b*c-1)/(b*c):=by field_simp [nb,nc] <;>ring
  rw [zeroSquareResidue,E,F,G,div_mul_div_comm,div_div_eq_mul_div]
  congr 1
  field_simp [nc] <;>ring

theorem pole_square_residue_fraction(a b c d:ℂ)(nb:b≠0):
    poleSquareResidue a b c d=((a*c-1)*(a*d-1)*b)/(b-a):=by
  have E:1-a/b=(b-a)/b:=by field_simp [nb]
  rw [poleSquareResidue,E,div_div_eq_mul_div]
  congr 1
  ring

theorem balanced_square_residue_product(a b c d:ℂ)
    (na:a≠0)(nb:b≠0)(nc:c≠0)(ab:a≠b)
    (ac:a*c≠1)(bc:b*c≠1)(Bal:a*b*c*d=1):
    zeroSquareResidue a b c d*poleSquareResidue a b c d=a*b*(c-d)/(a-b):=by
  rw [zero_square_residue_fraction a b c d na nb nc,pole_square_residue_fraction a b c d nb]
  have E:a*d-1=-(b*c-1)/(b*c):=by
    apply (eq_div_iff (mul_ne_zero nb nc)).mpr
    linear_combination Bal
  rw [E]
  field_simp [na,nb,nc,sub_ne_zero.mpr ab,sub_ne_zero.mpr ab.symm,sub_ne_zero.mpr ac,sub_ne_zero.mpr bc] <;>ring

def squareFlavorK(Y:Flavors):ℂ:=
  Y 0*Y 1*(Y 2-Y 3)/(Y 0-Y 1)

structure SquareFlavorRegular(Y:Flavors):Prop where
  ny:∀a,Y a≠0
  lowerPair:Y 0≠Y 1
  upperPair:Y 2≠Y 3
  cross02:Y 0*Y 2≠1
  cross03:Y 0*Y 3≠1
  cross12:Y 1*Y 2≠1
  cross13:Y 1*Y 3≠1
  balanced:balanced Y

theorem squareFlavorK_nonzero {Y:Flavors}(R:SquareFlavorRegular Y):squareFlavorK Y≠0:=
  div_ne_zero (mul_ne_zero (mul_ne_zero (R.ny 0) (R.ny 1)) (sub_ne_zero.mpr R.upperPair))
    (sub_ne_zero.mpr R.lowerPair)

theorem squareFlavorRegular_residue_products {Y:Flavors}(R:SquareFlavorRegular Y):
    squareResidueA Y (Y 2)⁻¹*squareResidueD Y (Y 1)=-squareFlavorK Y∧
    squareResidueC Y (Y 0)*squareResidueB Y (Y 3)⁻¹=-squareFlavorK Y∧
    squareResidueA Y (Y 2)⁻¹*squareResidueC Y (Y 0)=squareFlavorK Y∧
    squareResidueD Y (Y 1)*squareResidueB Y (Y 3)⁻¹=squareFlavorK Y:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have B:a*b*c*d=1:=by simpa [balanced,Fin.prod_univ_four,a,b,c,d] using R.balanced
  have A:squareResidueA Y c⁻¹=zeroSquareResidue a b c d:=by
    change (1-d*c⁻¹)/((1-c⁻¹/a)*(1-c⁻¹/b))=_
    rfl
  have D:squareResidueB Y d⁻¹=zeroSquareResidue a b d c:=by rfl
  have C:squareResidueC Y a=poleSquareResidue a b c d:=by rfl
  have E:squareResidueD Y b=poleSquareResidue b a d c:=by
    change ((1-c*b)*(1-d*b))/(1-b/a)=((1-d*b)*(1-c*b))/(1-b/a)
    ring
  have K:squareFlavorK Y=a*b*(c-d)/(a-b):=rfl
  have E1:zeroSquareResidue a b c d=zeroSquareResidue b a c d:=by unfold zeroSquareResidue;ring
  have E2:zeroSquareResidue a b d c=zeroSquareResidue b a d c:=by unfold zeroSquareResidue;ring
  have P1:poleSquareResidue b a d c=poleSquareResidue b a c d:=by unfold poleSquareResidue;ring
  have P2:poleSquareResidue a b c d=poleSquareResidue a b d c:=by unfold poleSquareResidue;ring
  rw [A,D,C,E,K]
  refine ⟨?_,?_,?_,?_⟩
  · rw [E1,P1,balanced_square_residue_product b a c d (R.ny 1) (R.ny 0) (R.ny 2)
      R.lowerPair.symm R.cross12 R.cross02 (by linear_combination B)]
    rw [show b-a=-(a-b) by ring,div_neg]
    ring
  · rw [P2,mul_comm]
    change zeroSquareResidue a b d c*poleSquareResidue a b d c=_
    rw [balanced_square_residue_product a b d c (R.ny 0) (R.ny 1) (R.ny 3)
      R.lowerPair R.cross03 R.cross13 (by linear_combination B)]
    ring
  · exact balanced_square_residue_product a b c d (R.ny 0) (R.ny 1) (R.ny 2)
      R.lowerPair R.cross02 R.cross12 B
  · rw [E2,mul_comm,balanced_square_residue_product b a d c (R.ny 1) (R.ny 0) (R.ny 3)
      R.lowerPair.symm R.cross13 R.cross03 (by linear_combination B)]
    rw [show b-a=-(a-b) by ring,div_neg]
    ring

variable {N:ℕ}
namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)

theorem isolated_boundary_ratio_values {Y:Flavors}{ξ η:Fin N→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y ξ η):
    η L.u/ξ L.x=(Y 2)⁻¹∧η L.v/ξ L.y=(Y 3)⁻¹∧
      η L.u/ξ L.y=Y 0∧η L.v/ξ L.x=Y 1:=by
  have A:1-Y 2*(η L.u/ξ L.x)=0:=H.zeroA
  have B:1-Y 3*(η L.v/ξ L.y)=0:=H.zeroC
  have C:1-(η L.u/ξ L.y)/Y 0=0:=H.zeroB
  have D:1-(η L.v/ξ L.x)/Y 1=0:=H.zeroD
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (ny 2)
    rw [←sub_eq_zero.mp A,mul_inv_cancel₀ (ny 2)]
  · apply mul_left_cancel₀ (ny 3)
    rw [←sub_eq_zero.mp B,mul_inv_cancel₀ (ny 3)]
  · exact (div_eq_one_iff_eq (ny 0)).mp (sub_eq_zero.mp C).symm
  · exact (div_eq_one_iff_eq (ny 1)).mp (sub_eq_zero.mp D).symm

end AlternatingSquareLabels

#print axioms squareFlavorRegular_residue_products
#print axioms AlternatingSquareLabels.isolated_boundary_ratio_values
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
