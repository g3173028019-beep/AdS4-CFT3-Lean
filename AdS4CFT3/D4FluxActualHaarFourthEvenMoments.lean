import AdS4CFT3.D4FluxActualHaarCoordinateGram
import AdS4CFT3.D4FluxActualRealScalarSpinOverlap

/-! # Exact fourth even moments of the genuine round S⁷ angular measure

The real skew orbital Green identity integrates the rotation
of the actual cubic-linear monomial x_i³ x_j to zero. For
distinct i,j this is the exact relation
  ∫ x_i⁴ = 3 ∫ x_i² x_j².
The actual unit-radius polynomial restriction and already
proved genuine second coordinate moment fix the common value.
No probability normalization is silently imposed: the
actual angular area is retained throughout.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarFourthEvenMoments
open D4FluxActualHaarCoordinateGram (area coordinate_diagonal)
open D4FluxActualRealScalarSpinOverlap (realScalar real_pair integral_generator_zero pair_add_right)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sub_right pairing_smul_right)
open D4FluxRealSphereRotationalGreen (pair generator)
open D4FluxRealSpherePolynomialDensity (coord evalPoly)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

def integralPoly:P→ₗ[ℂ]ℂ where
  toFun f:=pair (1:C(Sphere,ℂ)) (evalPoly f)
  map_add' f g:=by rw [map_add,pair_add_right]
  map_smul' a f:=by rw [map_smul,pairing_smul_right,smul_eq_mul,RingHom.id_apply]

theorem integralPoly_apply (f:P):integralPoly f=pair (1:C(Sphere,ℂ)) (evalPoly f):=rfl
theorem integral_generator (i j:Axis) (f:P):integralPoly (generator i j f)=0:=by
  rw [integralPoly_apply,←map_one evalPoly]
  exact integral_generator_zero i j f

theorem eval_X (i:Axis):evalPoly (X i)=coord i:=by simp [evalPoly]
theorem real_X (i:Axis):realScalar (X i:P):=by
  intro n
  rw [eval_X]
  simp [coord,complexify]

theorem integral_second (i:Axis):integralPoly ((X i:P)^2)=area/8:=by
  rw [integralPoly_apply,pow_two,←map_one evalPoly,←real_pair (X i) (X i) (real_X i),
    eval_X,coordinate_diagonal]

def diagonal (i:Axis):ℂ:=integralPoly ((X i:P)^4)
def squarePair (i j:Axis):ℂ:=integralPoly ((X i:P)^2*(X j:P)^2)

theorem orbital_quartic (i j:Axis) (h:i≠j):
    generator i j ((X i:P)^3*X j)=(X i:P)^4-3*((X i:P)^2*(X j:P)^2):=by
  simp only [generator,pderiv_mul,pderiv_pow,pderiv_X_self,pderiv_X_of_ne h,
    pderiv_X_of_ne (Ne.symm h)]
  norm_num
  ring

theorem diagonal_three (i j:Axis) (h:i≠j):diagonal i=3*squarePair i j:=by
  have E:=integral_generator i j ((X i:P)^3*X j)
  rw [orbital_quartic i j h,map_sub,show (3:P) * ((X i:P)^2*(X j:P)^2)=
    (3:ℂ) • ((X i:P)^2*(X j:P)^2) by simp [smul_eq_C_mul,map_ofNat],map_smul,smul_eq_mul] at E
  exact sub_eq_zero.mp E

theorem eval_radius:(evalPoly (∑j:Axis,(X j:P)^2))=1:=by
  ext n
  simp only [map_sum,map_pow,eval_X,ContinuousMap.sum_apply,ContinuousMap.pow_apply,ContinuousMap.one_apply]
  have H:(∑i:Axis,n.1 i^2)=1:=n.2
  change (∑i:Axis,((n.1 i:ℝ):ℂ)^2)=1
  exact_mod_cast H

theorem square_trace (i:Axis):(∑j:Axis,squarePair i j)=area/8:=by
  unfold squarePair
  rw [←map_sum,←Finset.mul_sum,integralPoly_apply,map_mul,eval_radius,mul_one,←integralPoly_apply,integral_second]

theorem squarePair_diag (i:Axis):squarePair i i=diagonal i:=by
  unfold squarePair diagonal
  rw [←pow_add]

theorem square_formula (i j:Axis):squarePair i j=if i=j then diagonal i else diagonal i/3:=by
  by_cases h:i=j
  · subst j
    simpa using squarePair_diag i
  · rw [if_neg h]
    linear_combination -(diagonal_three i j h)/3

theorem exact_diagonal (i:Axis):diagonal i=3*area/80:=by
  have E:=square_trace i
  simp_rw [square_formula i] at E
  have Q:(∑j:Axis,if i=j then diagonal i else diagonal i/3)=
      (∑j:Axis,((if i=j then diagonal i-diagonal i/3 else 0)+diagonal i/3)):=by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:i=j <;>simp [h]
  rw [Q,Finset.sum_add_distrib] at E
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  norm_num at E
  linear_combination 3*E/10

theorem exact_squarePair (i j:Axis):squarePair i j=if i=j then 3*area/80 else area/80:=by
  rw [square_formula,exact_diagonal]
  split_ifs <;>ring

end D4FluxActualHaarFourthEvenMoments
#print axioms AdS4CFT3.D4FluxActualHaarFourthEvenMoments.exact_squarePair
