import AdS4CFT3.TwistedABJMActualTripledComplementaryMatrixSimilarity

/-! # The same two-pair decomposition also gives the true neutral block
At character s=0 both physical pair phases in the off-diagonal formulas
are exactly one. The neutral block used in the one-sided comparison is
therefore literally the original neutral cyclic Fourier matrix. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block block_upper block_lower block_left_diag block_right_diag)
variable {N:ℕ}

theorem complementary_neutral_block {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)
    (b:Fin 2→ℂ)(B:∀a,b a≠0)(u v:Fin N→ℂ)
    (R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3)):
    block ω k (splitFugacity b) u v 0=twistedMatrix k (actualPairSlopes b u v) (fun _=>1):=by
  ext i j
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      rw [block_left_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]
    | inr j=>
      rw [block_upper]
      simp only [twistedMatrix,Matrix.of_apply,one_mul]
      exact actual_split_character_zero hω b B (v j/u i) (R i j)
  | inr i=>
    cases j with
    | inl j=>
      rw [block_lower hω,neg_zero]
      simp only [twistedMatrix,Matrix.of_apply,map_one,one_mul]
      exact congrArg Neg.neg (actual_split_character_zero hω b B (v i/u j) (R j i))
    | inr j=>
      rw [block_right_diag]
      simp only [twistedMatrix,Matrix.of_apply,original_edge_sum hω b B u v R]

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.complementary_neutral_block
