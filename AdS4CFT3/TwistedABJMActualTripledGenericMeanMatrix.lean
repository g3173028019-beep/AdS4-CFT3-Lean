import AdS4CFT3.TwistedABJMActualTripledGenericRankTwoEdges
import AdS4CFT3.TwistedABJMActualTripledAntipodalBlockSimilarity

/-! # Literal four-letter physical transverse matrix and its two-block mean correction
No complementary relation or sign premise. The centered four-letter
Jacobian shares the original diagonal, and its extra terms are constant
across each off-diagonal block. Opposite Fourier characters have the
opposite conjugate constant corrections, exactly. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block block_upper block_lower block_left_diag block_right_diag scale scale_ratio)
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev Node(N:ℕ):Type:=Fin N⊕Fin N
abbrev FourSlopes(N:ℕ):Type:=Fin 4→Fin N→Fin N→ℂ

def actualFourSlopes(Y:Flavors)(u v:Fin N→ℂ):FourSlopes N:=fun a i j=>centeredLetterSlope Y (v j/u i) a

def fourTwistedMatrix(k:ℕ)(g:FourSlopes N)(p:Fin 4→ℂ):Matrix (Node N) (Node N) ℂ:=
  Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if a=b then (k:ℂ)-∑j:Fin N,∑s:Fin 4,g s a j else 0
  | .inl a,.inr b=>∑s:Fin 4,p s*g s a b
  | .inr a,.inl b=> -(∑s:Fin 4,conj (p s)*g s b a)
  | .inr a,.inr b=>if a=b then (k:ℂ)+∑j:Fin N,∑s:Fin 4,g s j a else 0

def meanRankTwo(N:ℕ)(c d:ℂ):Matrix (Node N) (Node N) ℂ:=Matrix.of fun i j=>match i,j with
  | .inl _,.inr _=>c
  | .inr _,.inl _=>d
  | _,_=>0

def actualGenericBlockTwo(k:ℕ)(Y:Flavors)(u v:Fin N→ℂ):Matrix (Node N) (Node N) ℂ:=
  fourTwistedMatrix k (actualFourSlopes Y u v) (meanTwist Y)+meanRankTwo N (-meanCorrection Y) (-conj (meanCorrection Y))

def actualGenericBlockOne(k:ℕ)(Y:Flavors)(u v:Fin N→ℂ):Matrix (Node N) (Node N) ℂ:=
  fourTwistedMatrix k (actualFourSlopes Y u v) (fun a=>conj (meanTwist Y a))+meanRankTwo N (conj (meanCorrection Y)) (meanCorrection Y)

theorem actual_generic_edge_sum {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3))(i j:Fin N):
    (∑s:Fin 3,physicalSheetEdges ω Y u v s i j)=∑a:Fin 4,actualFourSlopes Y u v a i j:=by
  simpa [microscopicCharacter,physicalSheetEdges,actualFourSlopes] using actual_generic_mode_zero hω Y U (v j/u i) (R i j)

theorem actual_generic_second_similarity {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(nu:∀i,u i≠0)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3)):
    block ω k Y u v 2*Matrix.diagonal (scale 1 u v)=
      Matrix.diagonal (scale 1 u v)*actualGenericBlockTwo k Y u v:=by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag]
      simp only [actualGenericBlockTwo,Matrix.add_apply,fourTwistedMatrix,meanRankTwo,Matrix.of_apply,actual_generic_edge_sum hω Y U u v R,add_zero]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper]
      have E:=actual_generic_mode_two hω Y U (v j/u i) (R i j)
      change microscopicCharacter ω Y 3 2 (v j/u i)*(1*v j)^2=
        u i^2*((∑a:Fin 4,meanTwist Y a*centeredLetterSlope Y (v j/u i) a)+ -meanCorrection Y)
      rw [←scale_ratio (1:ℂ) u v nu i j,one_mul,←sub_eq_add_neg]
      calc
        _=u i^2*((v j/u i)^2*microscopicCharacter ω Y 3 2 (v j/u i)):=by ring
        _=_:=by rw [E]
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,show -(2:Fin 3)=1 by decide]
      have E:=actual_generic_mode_one hω Y U (v i/u j) (R j i)
      change (-microscopicCharacter ω Y 3 1 (v i/u j))*u j^2=
        (1*v i)^2*(-(∑a:Fin 4,conj (meanTwist Y a)*centeredLetterSlope Y (v i/u j) a)+ -conj (meanCorrection Y))
      rw [E,←scale_ratio (1:ℂ) u v nu j i,one_mul]
      ring
    | inr j=>
      rw [block_right_diag]
      simp only [actualGenericBlockTwo,Matrix.add_apply,fourTwistedMatrix,meanRankTwo,Matrix.of_apply,actual_generic_edge_sum hω Y U u v R,add_zero]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]

theorem actual_generic_first_similarity {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(nu:∀i,u i≠0)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3)):
    Matrix.diagonal (scale 1 u v)*block ω k Y u v 1=
      actualGenericBlockOne k Y u v*Matrix.diagonal (scale 1 u v):=by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag]
      simp only [actualGenericBlockOne,Matrix.add_apply,fourTwistedMatrix,meanRankTwo,Matrix.of_apply,actual_generic_edge_sum hω Y U u v R,add_zero]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper]
      have E:=actual_generic_mode_one hω Y U (v j/u i) (R i j)
      change u i^2*microscopicCharacter ω Y 3 1 (v j/u i)=
        ((∑a:Fin 4,conj (meanTwist Y a)*centeredLetterSlope Y (v j/u i) a)+conj (meanCorrection Y))*(1*v j)^2
      rw [E,←scale_ratio (1:ℂ) u v nu i j,one_mul]
      ring
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,show -(1:Fin 3)=2 by decide]
      have E:=actual_generic_mode_two hω Y U (v i/u j) (R j i)
      change (1*v i)^2*(-microscopicCharacter ω Y 3 2 (v i/u j))=
        (-(∑a:Fin 4,conj (conj (meanTwist Y a))*centeredLetterSlope Y (v i/u j) a)+meanCorrection Y)*u j^2
      simp only [Complex.conj_conj]
      rw [←scale_ratio (1:ℂ) u v nu j i,one_mul]
      calc
        _=u j^2*(-((v i/u j)^2*microscopicCharacter ω Y 3 2 (v i/u j))):=by ring
        _=_:=by rw [E];ring
    | inr j=>
      rw [block_right_diag]
      simp only [actualGenericBlockOne,Matrix.add_apply,fourTwistedMatrix,meanRankTwo,Matrix.of_apply,actual_generic_edge_sum hω Y U u v R,add_zero]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.actual_generic_second_similarity
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.actual_generic_first_similarity
