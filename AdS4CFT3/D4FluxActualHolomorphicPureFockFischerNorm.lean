import AdS4CFT3.D4FluxActualHolomorphicNullDerivativeNorm
import AdS4CFT3.D4FluxActualPureFockGradientHaarNorm
import AdS4CFT3.D4FluxActualPureFockDiagonalSlashGradient

/-! # Genuine complex holomorphic scalar × pure-ket normalized Fischer split

For a literal holomorphic degree N>0 monomial and an actual
constant Weyl ket, let A be the total occupation in the four
Clifford-active null directions. The true positive normal
ordinary branch has norm squared A/(N+3) times the input norm;
the negative ordinary branch has norm squared 1−A/(N+3).
The mixed overlap equals the positive norm because the diagonal
normal-Dirac readout is exactly 2A times the original scalar.
This proves actual Haar orthogonality of the two branches for
these complex charged modes, even when one branch is absent.
Real-mode averaging cannot give this polarization-specific rule.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicPureFockFischerNorm
open D4FluxActualHolomorphicNullDerivativeNorm (actual_null_derivative_norm actual_monomial_norm)
open D4FluxActualPureFockGradientHaarNorm (derivativeField exact_normal_fraction_sum input_norm pair_zero_left)
open D4FluxActualPureFockDiagonalSlashGradient (activeDegree active_le_degree exact_actual_monomial_diagonal)
open D4FluxActualPureFockDiracSelection (ketField enabled)
open D4FluxActualScalarNullBidegreeCount (split)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualOrdinaryHaarRankFromFischer (slash_evaluation)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair normalLift)
open D4FluxActualRealScalarSpinFischerNorm (fieldPair_sub_left fieldPair_sub_right fieldPair_swap)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_right)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaHopfPolynomialCoordinates (substitute)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

abbrev Ex:=Axis→₀ℕ
def pol (b:Bool) (s:Ket) (e:Ex):F:=liftSubst (ketField b s (monomial e 1))
def whole (b:Bool) (s:Ket) (e:Ex):Field:=evaluated b (pol b s e)
def positive (b:Bool) (s:Ket) (e:Ex) (n:ℕ):Field:=
  fun t=>(8+2*(n:ℂ))⁻¹ • normalLift b (evaluated (!b) (D actual (pol b s e))) t
def negative (b:Bool) (s:Ket) (e:Ex) (n:ℕ):Field:=
  whole b s e-positive b s e n
def ratio (b:Bool) (s:Ket) (e:Ex):ℂ:=(activeDegree b s e:ℂ)/((e.degree:ℂ)+3)

theorem actual_positive_field (b:Bool) (s:Ket) (e:Ex) (n:ℕ):
    positive b s e n=
      evaluated b (slash actual ((8+2*(n:ℂ))⁻¹ • D actual (pol b s e))):=by
  rw [map_smul]
  funext t
  change (8+2*(n:ℂ))⁻¹ • normalLift b (evaluated (!b) (D actual (pol b s e))) t=
    evalPoly ((8+2*(n:ℂ))⁻¹ • slash actual (D actual (pol b s e)) b t)
  rw [map_smul,←show evalPoly (slash actual (D actual (pol b s e)) b t)=
    normalLift b (evaluated (!b) (D actual (pol b s e))) t by
      exact congrFun (slash_evaluation b (D actual (pol b s e))) t]

theorem same_ket_positive (b:Bool) (s:Ket) (e:Ex) (n:ℕ) (H:e.degree=n+1):
    positive b s e n s=ratio b s e • evalPoly (substitute (monomial e 1)):=by
  rw [actual_positive_field,map_smul]
  change evalPoly ((8+2*(n:ℂ))⁻¹ • slash actual (D actual (pol b s e)) b s)=_
  rw [map_smul,pol,exact_actual_monomial_diagonal,map_smul,smul_smul]
  congr 1
  unfold ratio
  rw [H]
  push_cast
  rw [show ((n:ℂ)+1+3)=(n:ℂ)+4 by ring]
  have NZ:(8+2*(n:ℂ))≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  have NZ':(n:ℂ)+4≠0:=by exact_mod_cast (by omega:n+4≠0)
  have NZ'':4+(n:ℂ)≠0:=by simpa only [add_comm] using NZ'
  field_simp [NZ,NZ',NZ''] <;>ring

theorem whole_component (b:Bool) (s:Ket) (e:Ex) (t:Ket):
    whole b s e t=if t=s then evalPoly (substitute (monomial e 1)) else 0:=by
  unfold whole pol evaluated
  rw [lift_apply]
  by_cases H:t=s <;>simp [ketField,H]

theorem whole_norm (b:Bool) (s:Ket) (e:Ex) (H:(split e).2=0):
    fieldPair (whole b s e) (whole b s e)=radialMoment (split e).1:=by
  rw [whole,pol,input_norm,actual_monomial_norm e H]

theorem exact_derivative_sum (b:Bool) (s:Ket) (e:Ex) (H:(split e).2=0):
    (∑i:Axis,if enabled b s i=true then
      4*pair (derivativeField (monomial e 1) i) (derivativeField (monomial e 1) i) else 0)=
      4*(activeDegree b s e:ℂ)*((e.degree:ℂ)+3)*radialMoment (split e).1:=by
  calc
    _=∑i:Axis,4*((if enabled b s i=true then e i else 0:ℕ):ℂ)*((e.degree:ℂ)+3)*radialMoment (split e).1:=by
      apply Finset.sum_congr rfl
      intro i _
      by_cases T:enabled b s i=true
      · rw [if_pos T,if_pos T,derivativeField,actual_null_derivative_norm e H]
        ring
      · simp [T]
    _=_:=by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,←Nat.cast_sum,activeDegree]

theorem actual_positive_norm (b:Bool) (s:Ket) (e:Ex) (n:ℕ)
    (H:(split e).2=0) (E:e.degree=n+1):
    fieldPair (positive b s e n) (positive b s e n)=
      ratio b s e*fieldPair (whole b s e) (whole b s e):=by
  unfold positive pol
  rw [exact_normal_fraction_sum,
    exact_derivative_sum b s e H,whole_norm b s e H,ratio,E]
  push_cast
  rw [show ((n:ℂ)+1+3)=(n:ℂ)+4 by ring]
  have NZ:(8+2*(n:ℂ))≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  have NZ':(n:ℂ)+4≠0:=by exact_mod_cast (by omega:n+4≠0)
  have NZ'':4+(n:ℂ)≠0:=by simpa only [add_comm] using NZ'
  field_simp [NZ,NZ',NZ''] <;>ring

theorem exact_mixed_overlap (b:Bool) (s:Ket) (e:Ex) (n:ℕ) (E:e.degree=n+1):
    fieldPair (whole b s e) (positive b s e n)=
      ratio b s e*fieldPair (whole b s e) (whole b s e):=by
  rw [whole,pol,input_norm]
  unfold fieldPair
  rw [Finset.sum_eq_single s]
  · change pair (whole b s e s) (positive b s e n s)=_
    rw [whole_component,if_pos rfl,same_ket_positive b s e n E,pairing_smul_right]
  · intro t _ h
    change pair (whole b s e t) (positive b s e n t)=0
    rw [whole_component,if_neg h,pair_zero_left]
  · simp

theorem ratio_real (b:Bool) (s:Ket) (e:Ex):star (ratio b s e)=ratio b s e:=by
  unfold ratio
  simp

theorem mixed_reverse (b:Bool) (s:Ket) (e:Ex) (n:ℕ) (E:e.degree=n+1):
    fieldPair (positive b s e n) (whole b s e)=
      ratio b s e*fieldPair (whole b s e) (whole b s e):=by
  have H:=congrArg star (exact_mixed_overlap b s e n E)
  rw [fieldPair_swap,star_mul,ratio_real,fieldPair_swap] at H
  exact H.trans (mul_comm _ _)

theorem actual_orthogonal (b:Bool) (s:Ket) (e:Ex) (n:ℕ)
    (H:(split e).2=0) (E:e.degree=n+1):
    fieldPair (negative b s e n) (positive b s e n)=0:=by
  rw [negative,fieldPair_sub_left,exact_mixed_overlap b s e n E,
    actual_positive_norm b s e n H E,sub_self]

theorem actual_negative_norm (b:Bool) (s:Ket) (e:Ex) (n:ℕ)
    (H:(split e).2=0) (E:e.degree=n+1):
    fieldPair (negative b s e n) (negative b s e n)=
      (1-ratio b s e)*fieldPair (whole b s e) (whole b s e):=by
  calc
    _=fieldPair (negative b s e n) (whole b s e)-
        fieldPair (negative b s e n) (positive b s e n):=fieldPair_sub_right _ _ _
    _=_:=by
      rw [actual_orthogonal b s e n H E,sub_zero,negative,fieldPair_sub_left,
        mixed_reverse b s e n E]
      ring

theorem exact_complex_split (b:Bool) (s:Ket) (e:Ex) (n:ℕ)
    (H:(split e).2=0) (E:e.degree=n+1):
    fieldPair (negative b s e n) (negative b s e n)=
      (1-ratio b s e)*fieldPair (whole b s e) (whole b s e)∧
    fieldPair (positive b s e n) (positive b s e n)=
      ratio b s e*fieldPair (whole b s e) (whole b s e)∧
    fieldPair (negative b s e n) (positive b s e n)=0:=
  ⟨actual_negative_norm b s e n H E,actual_positive_norm b s e n H E,
    actual_orthogonal b s e n H E⟩

end D4FluxActualHolomorphicPureFockFischerNorm
#print axioms AdS4CFT3.D4FluxActualHolomorphicPureFockFischerNorm.exact_complex_split
