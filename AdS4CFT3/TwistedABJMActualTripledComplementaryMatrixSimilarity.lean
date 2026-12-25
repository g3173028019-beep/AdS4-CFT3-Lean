import AdS4CFT3.TwistedABJMActualTripledComplementaryFourierEdges
import AdS4CFT3.TwistedABJMActualTripledComplementaryTwistedMatrix
import AdS4CFT3.TwistedABJMActualTripledAntipodalBlockSimilarity
import AdS4CFT3.TwistedABJMCyclicOnShellHandle

/-! # The actual complementary-pair nonzero Fourier blocks are strict twisted matrices

Remove the exact separable relative-coordinate r² factor
using the nonzero diagonal scale u_i²,v_j². The two true
original transverse character matrices are thereby similar
to the corresponding exact twisted matrices with opposite
unit B_a² phases. Strict negative imaginary part of each
actual pair contribution proves both determinants nonzero.
The remaining input is the actual physical complementary
base strip sign, not a general split assertion or
subleading determinant estimate.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block block_upper block_lower block_left_diag block_right_diag scale scale_ratio scale_det_ne_zero)
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def actualPairSlopes (b:Fin 2→ℂ)(u v:Fin N→ℂ):TwistedEnergy.PairSlopes N:=
  fun a i j=>pairSlope b (v j/u i) a

theorem original_edge_sum {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(b:Fin 2→ℂ)(B:∀a,b a≠0)
    (u v:Fin N→ℂ)(R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3))(i j:Fin N):
    (∑s:Fin 3,physicalSheetEdges ω (splitFugacity b) u v s i j)=
      ∑a:Fin 2,actualPairSlopes b u v a i j:=by
  simpa [microscopicCharacter,physicalSheetEdges,actualPairSlopes] using
    actual_split_character_zero hω b B (v j/u i) (R i j)

theorem complementary_first_similarity {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)
    (b:Fin 2→ℂ)(B:∀a,b a≠0)(U:∀a,‖b a‖=1)(u v:Fin N→ℂ)
    (nu:∀i,u i≠0)(R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3)):
    Matrix.diagonal (scale 1 u v)*block ω k (splitFugacity b) u v 1=
      twistedMatrix k (actualPairSlopes b u v) (twistPhase b)*Matrix.diagonal (scale 1 u v):=by
  classical
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper]
      have E:=actual_split_character_one hω b B (v j/u i) (R i j)
      change u i^2*microscopicCharacter ω (splitFugacity b) 3 1 (v j/u i)=
        (∑a:Fin 2,twistPhase b a*pairSlope b (v j/u i) a)*(1*v j)^2
      rw [E,←mul_assoc,←one_mul (v j/u i),scale_ratio (1:ℂ) u v nu i j,mul_comm]
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,show -(1:Fin 3)=2 by decide]
      have E:=actual_split_character_two hω b B U (v i/u j) (R j i)
      change (1*v i)^2*(-microscopicCharacter ω (splitFugacity b) 3 2 (v i/u j))=
        (-(∑a:Fin 2,conj (twistPhase b a)*pairSlope b (v i/u j) a))*u j^2
      rw [←scale_ratio (1:ℂ) u v nu j i,one_mul]
      calc
        _=u j^2*(-((v i/u j)^2*microscopicCharacter ω (splitFugacity b) 3 2 (v i/u j))):=by ring
        _=_:=by rw [E,mul_comm]
    | inr j=>
      rw [block_right_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]

theorem complementary_second_similarity {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)
    (b:Fin 2→ℂ)(B:∀a,b a≠0)(U:∀a,‖b a‖=1)(u v:Fin N→ℂ)
    (nu:∀i,u i≠0)(R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3)):
    block ω k (splitFugacity b) u v 2*Matrix.diagonal (scale 1 u v)=
      Matrix.diagonal (scale 1 u v)*twistedMatrix k (actualPairSlopes b u v) (fun a=>conj (twistPhase b a)):=by
  classical
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]
    | inr j=>
      rw [block_upper]
      have E:=actual_split_character_two hω b B U (v j/u i) (R i j)
      change microscopicCharacter ω (splitFugacity b) 3 2 (v j/u i)*(1*v j)^2=
        u i^2*(∑a:Fin 2,conj (twistPhase b a)*pairSlope b (v j/u i) a)
      rw [←scale_ratio (1:ℂ) u v nu i j,one_mul]
      calc
        _=u i^2*((v j/u i)^2*microscopicCharacter ω (splitFugacity b) 3 2 (v j/u i)):=by ring
        _=_:=by rw [E]
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,show -(2:Fin 3)=1 by decide]
      have E:=actual_split_character_one hω b B (v i/u j) (R j i)
      change (-microscopicCharacter ω (splitFugacity b) 3 1 (v i/u j))*u j^2=
        (1*v i)^2*(-(∑a:Fin 2,conj (conj (twistPhase b a))*pairSlope b (v i/u j) a))
      simp only [Complex.conj_conj]
      rw [E,←scale_ratio (1:ℂ) u v nu j i,one_mul]
      ring
    | inr j=>
      rw [block_right_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · simp [E]


end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.complementary_first_similarity
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.complementary_second_similarity
