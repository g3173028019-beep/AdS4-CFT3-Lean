import AdS4CFT3.D4FluxActualPureFockDiracSelection
import AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer

/-! # Exact complex scalar × pure-Fock Dirac gradient Haar norm

Do not apply the real-vector Clifford norm formula to complex
gradients. For a single Fock ket the four *active* null derivatives
belong to four distinct actual output ket slots. Their Haar
pairings are orthogonal for that reason, independently of the
polynomial exponent structure. The multipliers have exact norm
squared 4. Thus every complex scalar polynomial times one ket
has a true Dirac-gradient Haar norm equal to four times the sum
of the squared norms of exactly the active complex derivatives.
This includes vanishing lower modes and is the required complex
angular normalization before any bulk interaction interpretation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureFockGradientHaarNorm
open D4FluxActualPureFockDiracSelection (ketField enabled enabled_coeff enabled_unique flip_back ket_dirac_component)
open D4FluxRaritaHopfNullClifford (active coefficient)
open D4FluxRaritaHopfPolynomialCoordinates (substitute substitute_C)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply D_intertwiner)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair normalLift normal_isometry scaled_field_norm)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right pairing_sum_right)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaActualPolynomialOps (P actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

def derivativeField (f:P) (i:Axis):C(Sphere,ℂ):=evalPoly (substitute (pderiv i f))

def axisField (b:Bool) (s:Ket) (f:P) (i:Axis):Field:=
  fun t=>if t=flip i s then (coefficient (!b) i (flip i s):ℂ) • derivativeField f i else 0

theorem exact_gradient_expansion (b:Bool) (s:Ket) (f:P):
    evaluated (!b) (D actual (liftSubst (ketField b s f)))=
      ∑i:Axis,axisField b s f i:=by
  funext t
  change evalPoly ((D actual (liftSubst (ketField b s f))) (!b) t)=_
  rw [D_intertwiner,lift_apply,ket_dirac_component]
  simp only [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:t=flip i s
  · subst t
    rw [if_pos (flip_back i s)]
    simp only [axisField,if_true,derivativeField,map_mul,substitute_C,
      ←smul_eq_C_mul,map_smul]
  · have J:flip i t≠s:=by
      intro E
      apply H
      rw [←E,flip_back]
    simp [axisField,H,J]

theorem pair_zero_left (w:C(Sphere,ℂ)):pair 0 w=0:=by
  unfold pair;rw [map_zero,inner_zero_left]
theorem pair_zero_right (w:C(Sphere,ℂ)):pair w 0=0:=by
  unfold pair;rw [map_zero,inner_zero_right]
theorem pair_sum_left {I:Type*} [Fintype I] (f:I→C(Sphere,ℂ)) (g:C(Sphere,ℂ)):
    pair (∑i,f i) g=∑i,pair (f i) g:=by
  unfold pair;rw [map_sum,sum_inner]
theorem field_sum_left {I:Type*} [Fintype I] (f:I→Field) (g:Field):
    fieldPair (∑i,f i) g=∑i,fieldPair (f i) g:=by
  simp only [fieldPair,Finset.sum_apply,pair_sum_left]
  exact Finset.sum_comm
theorem field_sum_right {I:Type*} [Fintype I] (f:Field) (g:I→Field):
    fieldPair f (∑i,g i)=∑i,fieldPair f (g i):=by
  simp only [fieldPair,Finset.sum_apply,pairing_sum_right]
  exact Finset.sum_comm

theorem axis_zero (b:Bool) (s:Ket) (f:P) (i:Axis) (h:enabled b s i≠true):
    axisField b s f i=0:=by
  have Z:coefficient (!b) i (flip i s)=0:=
    not_ne_iff.mp (fun E=>h ((enabled_coeff b s i).mp E))
  funext t
  simp [axisField,Z]

theorem axis_orthogonal (b:Bool) (s:Ket) (f:P) (i j:Axis) (h:i≠j):
    fieldPair (axisField b s f i) (axisField b s f j)=0:=by
  by_cases I:enabled b s i=true
  · by_cases J:enabled b s j=true
    · have E:flip i s≠flip j s:=fun W=>h (enabled_unique b s i j I J W)
      unfold fieldPair
      apply Finset.sum_eq_zero
      intro t _
      by_cases T:t=flip i s
      · have V:t≠flip j s:=T ▸ E
        simp [axisField,V,pair_zero_right]
      · simp [axisField,T,pair_zero_left]
    · rw [axis_zero b s f j J]
      simp [fieldPair,pair_zero_right]
  · rw [axis_zero b s f i I]
    simp [fieldPair,pair_zero_left]

theorem coefficient_norm (b:Bool) (s:Ket) (i:Axis):
    star (coefficient (!b) i (flip i s):ℂ)*(coefficient (!b) i (flip i s):ℂ)=
      if enabled b s i=true then 4 else 0:=by
  by_cases H:enabled b s i=true
  · rw [if_pos H]
    change active (!b) i (flip i s)=true at H
    unfold coefficient
    rw [if_pos H]
    split_ifs <;>norm_num
  · have Z:coefficient (!b) i (flip i s)=0:=
      not_ne_iff.mp (fun E=>H ((enabled_coeff b s i).mp E))
    simp [H,Z]

theorem axis_norm (b:Bool) (s:Ket) (f:P) (i:Axis):
    fieldPair (axisField b s f i) (axisField b s f i)=
      if enabled b s i=true then
        4*pair (derivativeField f i) (derivativeField f i) else 0:=by
  unfold fieldPair
  rw [Finset.sum_eq_single (flip i s)]
  · simp only [axisField,if_true,pairing_smul_left,pairing_smul_right]
    rw [←mul_assoc,mul_comm (coefficient (!b) i (flip i s):ℂ) (star (coefficient (!b) i (flip i s):ℂ)),coefficient_norm]
    split_ifs <;>ring
  · intro t _ h
    simp [axisField,h,pair_zero_left]
  · simp

/-- The true complex gradient norm is a weighted sum of exactly
    four independently selected scalar null derivatives. -/
theorem exact_complex_gradient_norm (b:Bool) (s:Ket) (f:P):
    fieldPair (evaluated (!b) (D actual (liftSubst (ketField b s f))))
      (evaluated (!b) (D actual (liftSubst (ketField b s f))))=
      ∑i:Axis,if enabled b s i=true then
        4*pair (derivativeField f i) (derivativeField f i) else 0:=by
  rw [exact_gradient_expansion,field_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_sum_right,Finset.sum_eq_single i]
  · exact axis_norm b s f i
  · intro j _ hj
    exact axis_orthogonal b s f i j (Ne.symm hj)
  · simp

theorem input_norm (b:Bool) (s:Ket) (f:P):
    fieldPair (evaluated b (liftSubst (ketField b s f))) (evaluated b (liftSubst (ketField b s f)))=
      pair (evalPoly (substitute f)) (evalPoly (substitute f)):=by
  unfold fieldPair evaluated
  simp only [lift_apply,ketField,true_and]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ h
    simp [h,pair_zero_left]
  · simp

/-- Norm of the genuine normal-transformed lower coefficient of the
    degree-(n+1) Fischer split. Its actual denominator is 8+2n. -/
theorem exact_normal_fraction_sum (b:Bool) (s:Ket) (f:P) (n:ℕ):
    let v:=evaluated (!b) (D actual (liftSubst (ketField b s f)))
    let w:Field:=fun t=>(8+2*(n:ℂ))⁻¹ • normalLift b v t
    fieldPair w w=((8+2*(n:ℂ))⁻¹)^2*
      (∑i:Axis,if enabled b s i=true then
        4*pair (derivativeField f i) (derivativeField f i) else 0):=by
  dsimp only
  rw [scaled_field_norm,normal_isometry,exact_complex_gradient_norm]
  have H:star ((8+2*(n:ℂ))⁻¹)=(8+2*(n:ℂ))⁻¹:=by simp
  rw [H,pow_two]

end D4FluxActualPureFockGradientHaarNorm
#print axioms AdS4CFT3.D4FluxActualPureFockGradientHaarNorm.exact_complex_gradient_norm
#print axioms AdS4CFT3.D4FluxActualPureFockGradientHaarNorm.exact_normal_fraction_sum
