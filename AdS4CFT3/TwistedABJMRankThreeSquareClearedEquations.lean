import AdS4CFT3.TwistedABJMRankThreeReducedRegularity
/-! # Denominator-cleared equations for the genuine rank-three isolated square
The two reduced equations of the complete finite nonzero original
Bethe limit can be expressed with only polynomial dependence on
the remaining ratio z. Importantly both inverse-argument matter
factors are cleared homogeneously with the true two-node numerator
and denominator. No artificial division by a vanishing letter is
made; the five original regularities are used explicitly.
The mutual exterior ratio r remains on its finite degree-k branch. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

def squareHomNum(Y:Flavors)(x y:ℂ):ℂ:=(Y 0*Y 1)*edgeNum Y x y

theorem squareHomNum_div(Y:Flavors){x y:ℂ}(nx:x≠0):
    squareHomNum Y x y/edgeDen Y x y=matter Y (y/x):=by
  rw [←homogeneousLink_is_actual Y nx]
  unfold squareHomNum homogeneousLink
  rw [mul_div_assoc]

structure ExteriorFractions where
  na:ℂ
  da:ℂ
  nb:ℂ
  db:ℂ
  nc:ℂ
  dc:ℂ
  nd:ℂ
  dd:ℂ
  ns:ℂ

def rankThreeExteriorFractions(k:ℕ)(τ:ℂ)(Y:Flavors)(z r:ℂ):ExteriorFractions where
  na:=squareHomNum Y 1 z
  da:=edgeDen Y 1 z
  nb:=((Y 0*Y 2)⁻¹)^k*squareHomNum Y 1 (z*Y 0*Y 2)
  db:=edgeDen Y 1 (z*Y 0*Y 2)
  nc:=τ*((Y 2)⁻¹)^k*squareHomNum Y (z*Y 2) r
  dc:=edgeDen Y (z*Y 2) r
  nd:=τ*(Y 1)^k*squareHomNum Y z (Y 1*r)
  dd:=edgeDen Y z (Y 1*r)
  ns:=τ*z^k*squareHomNum Y 1 z*squareHomNum Y 1 (z*Y 0*Y 2)*matter Y r

namespace ExteriorFractions
def firstPolynomialValue(E:ExteriorFractions):ℂ:=E.na*E.nb*E.dc*E.dd-E.nc*E.nd*E.da*E.db
def secondPolynomialValue(E:ExteriorFractions)(K:ℂ):ℂ:=
  E.ns*(E.nc*E.db-E.nb*E.dc)-K*E.nb*E.db*(E.na*E.dc-E.nc*E.da)

theorem actual_fraction_equations_clear(E:ExteriorFractions)(K:ℂ)
    (na:E.da≠0)(nb:E.db≠0)(nc:E.dc≠0)(nd:E.dd≠0)
    (P:(E.na/E.da)*(E.nb/E.db)=(E.nc/E.dc)*(E.nd/E.dd))
    (Q:(E.ns/(E.da*E.db))*(E.nc/E.dc-E.nb/E.db)=
      K*(E.nb/E.db)*(E.na/E.da-E.nc/E.dc)):
    E.firstPolynomialValue=0∧E.secondPolynomialValue K=0:=by
  constructor
  · unfold firstPolynomialValue
    field_simp [na,nb,nc,nd] at P
    linear_combination P
  · unfold secondPolynomialValue
    field_simp [na,nb,nc] at Q
    linear_combination Q
end ExteriorFractions

theorem rank_three_fraction_values(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r):
    let E:=rankThreeExteriorFractions k τ Y z r
    E.da≠0∧E.db≠0∧E.dc≠0∧E.dd≠0∧
      E.na/E.da=rankThreeReducedA Y z∧
      E.nb/E.db=rankThreeReducedB k Y z∧
      E.nc/E.dc=rankThreeReducedC k τ Y z r∧
      E.nd/E.dd=rankThreeReducedD k τ Y z r∧
      E.ns/(E.da*E.db)=rankThreeReducedScale k τ Y z r:=by
  let E:=rankThreeExteriorFractions k τ Y z r
  have Z:z*Y 2≠0:=mul_ne_zero H.1 (ny 2)
  have A:regularEdge Y 1 z:=regular_homogeneous_edge one_ne_zero (by simpa using H.2.2.1)
  have B:regularEdge Y 1 (z*Y 0*Y 2):=regular_homogeneous_edge one_ne_zero (by simpa using H.2.2.2.1)
  have C:regularEdge Y (z*Y 2) r:=regular_homogeneous_edge Z H.2.2.2.2.1
  have D:regularEdge Y z (Y 1*r):=regular_homogeneous_edge H.1 H.2.2.2.2.2.1
  have E1:E.na/E.da=rankThreeReducedA Y z:=by
    change squareHomNum Y 1 z/edgeDen Y 1 z=matter Y z
    rw [squareHomNum_div Y one_ne_zero,div_one]
  have E2:E.nb/E.db=rankThreeReducedB k Y z:=by
    unfold E rankThreeExteriorFractions rankThreeReducedB
    rw [mul_div_assoc,squareHomNum_div Y one_ne_zero,div_one]
  have E3:E.nc/E.dc=rankThreeReducedC k τ Y z r:=by
    unfold E rankThreeExteriorFractions rankThreeReducedC
    rw [mul_div_assoc,squareHomNum_div Y Z]
  have E4:E.nd/E.dd=rankThreeReducedD k τ Y z r:=by
    unfold E rankThreeExteriorFractions rankThreeReducedD
    rw [mul_div_assoc,squareHomNum_div Y H.1]
  have S:E.ns/(E.da*E.db)=rankThreeReducedScale k τ Y z r:=by
    unfold E rankThreeExteriorFractions rankThreeReducedScale
    have P:=squareHomNum_div Y (x:=1) (y:=z) one_ne_zero
    have Q:=squareHomNum_div Y (x:=1) (y:=z*Y 0*Y 2) one_ne_zero
    rw [div_one] at P Q
    rw [←P,←Q]
    ring
  exact ⟨A.2,B.2,C.2,D.2,E1,E2,E3,E4,S⟩

theorem original_rank_three_square_reduced_equations_clear(k:ℕ)(τ:ℂ)
    {Y:Flavors}(ny:∀a,Y a≠0){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)
    (P:rankThreeReducedA Y z*rankThreeReducedB k Y z=
      rankThreeReducedC k τ Y z r*rankThreeReducedD k τ Y z r)
    (Q:rankThreeReducedScale k τ Y z r*(rankThreeReducedC k τ Y z r-rankThreeReducedB k Y z)=
      squareFlavorK Y*rankThreeReducedB k Y z*(rankThreeReducedA Y z-rankThreeReducedC k τ Y z r)):
    let E:=rankThreeExteriorFractions k τ Y z r
    E.firstPolynomialValue=0∧E.secondPolynomialValue (squareFlavorK Y)=0:=by
  obtain ⟨a,b,c,d,A,B,C,D,S⟩:=rank_three_fraction_values k τ ny H
  rw [←A,←B,←C,←D] at P
  rw [←S,←C,←B,←A] at Q
  exact ExteriorFractions.actual_fraction_equations_clear _ _ a b c d P Q

#print axioms original_rank_three_square_reduced_equations_clear
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
