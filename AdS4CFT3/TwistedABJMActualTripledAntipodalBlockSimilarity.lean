import AdS4CFT3.TwistedABJMActualTripledAntipodalFourierEdges
import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian

/-! # Both actual transverse three-sheet blocks are similar to the neutral block

For the paired antipodal fugacity subfamily, the exact
character-locking edge ratios separate as
 (B*v_j/u_i)^2=(B*v_j)^2/u_i^2.
Consequently the two transverse blocks of the original
logarithmic Jacobian are conjugate to its neutral block by
mutually inverse diagonal changes of basis. The proof uses
the actual off-diagonal characters with their opposite
orientation and does not discard either mode. Every node
scale is nonzero for a genuine torus configuration.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
variable {J:Type*}[Fintype J]

theorem char_comm (ω:ℂ)(s t:Fin 3):charValue ω s t=charValue ω t s:=by
  rw [charValue,charValue,←pow_mul,←pow_mul,Nat.mul_comm]

theorem char_neg_swap {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(s t:Fin 3):
    charValue ω (-t) s=charValue ω t (-s):=by
  have H:charValue ω (-t) s*charValue ω t s=1:=by
    rw [←char_adds hω,neg_add_cancel]
    simp [charValue]
  have K:charValue ω t (-s)*charValue ω t s=1:=by
    rw [char_comm ω t (-s),char_comm ω t s,←char_adds hω,neg_add_cancel]
    simp [charValue]
  exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero (by decide)))) (H.trans K.symm)

def block (ω k:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin 3):Matrix (J⊕J) (J⊕J) ℂ:=
  characterMode ω (sheetEntry k (physicalSheetEdges (d:=3) ω Y u v)) s

theorem block_upper (ω k:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin 3)(i j:J):
    block ω k Y u v s (.inl i) (.inr j)=microscopicCharacter ω Y 3 s.val (v j/u i):=by
  simp only [block,characterMode,Matrix.of_apply,sheetEntry,physicalSheetEdges,microscopicCharacter,charValue]
  exact sum_congr rfl (fun t _=>mul_comm _ _)

theorem block_lower {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin 3)(i j:J):
    block ω k Y u v s (.inr j) (.inl i)= -microscopicCharacter ω Y 3 (-s).val (v j/u i):=by
  simp only [block,characterMode,Matrix.of_apply,sheetEntry,physicalSheetEdges,neg_mul,sum_neg_distrib]
  apply congrArg Neg.neg
  conv_lhs => rw [←Equiv.sum_comp (Equiv.neg (Fin 3))]
  simp only [Equiv.neg_apply,neg_neg,microscopicCharacter]
  apply sum_congr rfl
  intro t _
  change tangentEdge Y (sheet ω t (v j/u i))*charValue ω (-t) s=charValue ω t (-s)*tangentEdge Y (sheet ω t (v j/u i))
  rw [char_neg_swap hω s t,mul_comm]

theorem block_left_diag (ω k:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin 3)(i j:J):
    block ω k Y u v s (.inl i) (.inl j)=
      if i=j then k-∑v0:J,∑t:Fin 3,physicalSheetEdges ω Y u v t i v0 else 0:=by
  classical
  simp only [block,characterMode,Matrix.of_apply,sheetEntry]
  by_cases E:i=j <;>simp [E,charValue]

theorem block_right_diag (ω k:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin 3)(i j:J):
    block ω k Y u v s (.inr i) (.inr j)=
      if i=j then k+∑u0:J,∑t:Fin 3,physicalSheetEdges ω Y u v t u0 i else 0:=by
  classical
  simp only [block,characterMode,Matrix.of_apply,sheetEntry]
  by_cases E:i=j <;>simp [E,charValue]

def scale (b:ℂ)(u v:J→ℂ):J⊕J→ℂ:=
  Sum.elim (fun i=>u i^2) (fun j=>(b*v j)^2)

theorem scale_ratio (b:ℂ)(u v:J→ℂ)(nu:∀i,u i≠0)(i j:J):
    u i^2*(b*(v j/u i))^2=(b*v j)^2:=by
  field_simp [nu i]

theorem scale_det_ne_zero {b:ℂ}(hb:b≠0)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0):
    (Matrix.diagonal (scale b u v)).det≠0:=by
  classical
  rw [Matrix.det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | inl i=>exact pow_ne_zero _ (nu i)
  | inr i=>exact pow_ne_zero _ (mul_ne_zero hb (nv i))

theorem paired_first_similarity {ω b:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)(k:ℂ)(u v:J→ℂ)
    (nu:∀i,u i≠0)(R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3)):
    Matrix.diagonal (scale b u v)*block ω k (pairedFugacity b) u v 1=
      block ω k (pairedFugacity b) u v 0*Matrix.diagonal (scale b u v):=by
  classical
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag,block_left_diag]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper,block_upper]
      have H:= (actual_paired_character_lock hω hb (R i j)).1
      change u i^2*microscopicCharacter ω (pairedFugacity b) 3 1 (v j/u i)=
        microscopicCharacter ω (pairedFugacity b) 3 0 (v j/u i)*(b*v j)^2
      rw [H,←mul_assoc,scale_ratio b u v nu i j,mul_comm]
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,block_lower hω]
      rw [show -(1:Fin 3)=2 by decide,neg_zero]
      have H:= (actual_paired_character_lock hω hb (R j i)).2
      change (b*v i)^2*(-microscopicCharacter ω (pairedFugacity b) 3 2 (v i/u j))=
        (-microscopicCharacter ω (pairedFugacity b) 3 0 (v i/u j))*u j^2
      rw [←scale_ratio b u v nu j i]
      calc
        _=u j^2*(-((b*(v i/u j))^2*microscopicCharacter ω (pairedFugacity b) 3 2 (v i/u j))):=by ring
        _=_:=by rw [H,mul_comm]
    | inr j=>
      rw [block_right_diag,block_right_diag]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]

theorem paired_second_similarity {ω b:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)(k:ℂ)(u v:J→ℂ)
    (nu:∀i,u i≠0)(R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3)):
    block ω k (pairedFugacity b) u v 2*Matrix.diagonal (scale b u v)=
      Matrix.diagonal (scale b u v)*block ω k (pairedFugacity b) u v 0:=by
  classical
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag,block_left_diag]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper,block_upper]
      have H:= (actual_paired_character_lock hω hb (R i j)).2
      change microscopicCharacter ω (pairedFugacity b) 3 2 (v j/u i)*(b*v j)^2=
        u i^2*microscopicCharacter ω (pairedFugacity b) 3 0 (v j/u i)
      rw [←scale_ratio b u v nu i j]
      calc
        _=u i^2*((b*(v j/u i))^2*microscopicCharacter ω (pairedFugacity b) 3 2 (v j/u i)):=by ring
        _=_:=by rw [H]
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,block_lower hω]
      rw [show -(2:Fin 3)=1 by decide,neg_zero]
      have H:= (actual_paired_character_lock hω hb (R j i)).1
      change (-microscopicCharacter ω (pairedFugacity b) 3 1 (v i/u j))*u j^2=
        (b*v i)^2*(-microscopicCharacter ω (pairedFugacity b) 3 0 (v i/u j))
      rw [H,←scale_ratio b u v nu j i]
      ring
    | inr j=>
      rw [block_right_diag,block_right_diag]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]

theorem paired_transverse_det_equal {ω b:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)(k:ℂ)(u v:J→ℂ)
    (nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3)):
    (block ω k (pairedFugacity b) u v 1).det=(block ω k (pairedFugacity b) u v 0).det∧
      (block ω k (pairedFugacity b) u v 2).det=(block ω k (pairedFugacity b) u v 0).det:=by
  classical
  have U:=congrArg Matrix.det (paired_first_similarity hω hb k u v nu R)
  have V:=congrArg Matrix.det (paired_second_similarity hω hb k u v nu R)
  simp only [Matrix.det_mul] at U V
  have D:=scale_det_ne_zero hb u v nu nv
  exact ⟨mul_left_cancel₀ D (U.trans (mul_comm _ _)),mul_right_cancel₀ D (V.trans (mul_comm _ _))⟩

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.paired_transverse_det_equal
