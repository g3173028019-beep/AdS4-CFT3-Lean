import AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicFixture
import AdS4CFT3.D4FluxActualQuadraticHaarNorm

/-! # Probability-unit normalized neutral scalar angular cubic

The actual bare neutral h_A²h_C integral was Area/30. Here derive
the actual norms of h_A and h_C from the already checked real
Cartesian fourth moments, then divide by the true nonzero sphere
area and normalize each field individually. The dimensionless
unit-probability-L² angular coefficient is √5/3. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicNormalization
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply diagonal squarePair exact_diagonal exact_squarePair eval_X)
open D4FluxActualNeutralQuadrupoleCubicFixture (R e o e_ne_o e_inj o_inj hA hC actual_hA_squared_hC)
open D4FluxActualQuadraticHaarNorm (area_nonzero)
open D4FluxActualRealScalarSpinOverlap (realScalar real_pair)
open D4FluxRealSpherePolynomialDensity (evalPoly coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSphereRotationalGreen (pair)
open MvPolynomial
theorem R_square (i:Fin 4):integralPoly (R i^2)=area/10:=by
  have E:R i^2=(X (e i):P)^4+(2:ℂ) • ((X (e i):P)^2*(X (o i))^2)+(X (o i):P)^4:=by
    unfold D4FluxActualNeutralQuadrupoleCubicFixture.R;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [E,map_add,map_add,map_smul,smul_eq_mul]
  change diagonal (e i)+2*squarePair (e i) (o i)+diagonal (o i)=_
  rw [exact_diagonal,exact_diagonal,exact_squarePair,if_neg (e_ne_o i i)]
  ring
theorem R_other {i j:Fin 4} (h:i≠j):integralPoly (R i*R j)=area/20:=by
  have E:R i*R j=(X (e i):P)^2*(X (e j))^2+
      (X (e i):P)^2*(X (o j))^2+(X (o i):P)^2*(X (e j))^2+
      (X (o i):P)^2*(X (o j))^2:=by unfold D4FluxActualNeutralQuadrupoleCubicFixture.R;ring
  rw [E,map_add,map_add,map_add]
  change squarePair (e i) (e j)+squarePair (e i) (o j)+squarePair (o i) (e j)+squarePair (o i) (o j)=_
  simp only [exact_squarePair,if_neg (e_inj.ne h),if_neg (e_ne_o i j),
    if_neg (Ne.symm (e_ne_o j i)),if_neg (o_inj.ne h)]
  ring
theorem hA_square:integralPoly (hA^2)=area/10:=by
  have E:hA^2=R 0^2+R 1^2-(2:ℂ) • (R 0*R 1):=by
    unfold hA;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [E,map_sub,map_add,map_smul,smul_eq_mul,R_square,R_square,R_other (by decide)]
  ring
theorem hC_square:integralPoly (hC^2)=area/5:=by
  have E:hC^2=R 0^2+R 1^2+R 2^2+R 3^2+
      (2:ℂ) • (R 0*R 1+R 2*R 3-R 0*R 2-R 0*R 3-R 1*R 2-R 1*R 3):=by
    unfold hC;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [E]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,R_square,
    R_other (by decide:(0:Fin 4)≠1),R_other (by decide:(2:Fin 4)≠3),
    R_other (by decide:(0:Fin 4)≠2),R_other (by decide:(0:Fin 4)≠3),
    R_other (by decide:(1:Fin 4)≠2),R_other (by decide:(1:Fin 4)≠3)]
  ring
theorem real_R (i:Fin 4):realScalar (R i):=by
  intro n
  simp [D4FluxActualNeutralQuadrupoleCubicFixture.R,map_add,map_pow,D4FluxActualHaarFourthEvenMoments.eval_X,coord,complexify]
theorem real_hA:realScalar hA:=by
  intro n;unfold hA
  simp only [map_sub,ContinuousMap.sub_apply,star_sub]
  rw [real_R 0 n,real_R 1 n]
theorem real_hC:realScalar hC:=by
  intro n;unfold hC
  simp only [map_add,map_sub,ContinuousMap.add_apply,ContinuousMap.sub_apply,star_add,star_sub]
  rw [real_R 0 n,real_R 1 n,real_R 2 n,real_R 3 n]
def probabilityNormSquared (p:P):ℝ:=(pair (evalPoly p) (evalPoly p)/area).re
theorem norm_hA:probabilityNormSquared hA=1/10:=by
  unfold probabilityNormSquared
  rw [real_pair _ _ real_hA,map_one,←integralPoly_apply,←pow_two,hA_square]
  have E:(area/10)/area=(1:ℂ)/10:=by field_simp [area_nonzero]
  rw [E];norm_num
theorem norm_hC:probabilityNormSquared hC=1/5:=by
  unfold probabilityNormSquared
  rw [real_pair _ _ real_hC,map_one,←integralPoly_apply,←pow_two,hC_square]
  have E:(area/5)/area=(1:ℂ)/5:=by field_simp [area_nonzero]
  rw [E];norm_num
def unitProbabilityCubic:ℝ:=
  ((integralPoly (hA^2*hC))/area).re/
    ((Real.sqrt (probabilityNormSquared hA))^2*Real.sqrt (probabilityNormSquared hC))
theorem exact_unit_probability_cubic:unitProbabilityCubic=Real.sqrt 5/3:=by
  unfold unitProbabilityCubic
  rw [actual_hA_squared_hC,norm_hA,norm_hC]
  have E:(area/30)/area=(1:ℂ)/30:=by field_simp [area_nonzero]
  rw [E,Real.sq_sqrt (by norm_num:0≤(1:ℝ)/10),Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
  norm_num
  field_simp [show Real.sqrt 5≠0 by positivity] <;> norm_num
end AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicNormalization
#print axioms AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicNormalization.exact_unit_probability_cubic
