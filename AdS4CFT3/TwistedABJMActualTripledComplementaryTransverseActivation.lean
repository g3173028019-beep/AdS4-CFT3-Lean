import AdS4CFT3.TwistedABJMActualTripledComplementaryMatrixSimilarity
/-! # Nonsingularity of the exact complementary transverse blocks
Use the previous independently verified full matrix identities
and a short determinant transport lemma. No entrywise
elaboration is needed at this final nonzero conclusion.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block scale scale_det_ne_zero)
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

theorem det_nonzero_from_left_intertwine {I:Type*}[Fintype I][DecidableEq I]
    {D A C:Matrix I I ℂ}(H:D*A=C*D)(HD:D.det≠0)(HC:C.det≠0):A.det≠0:=by
  intro E
  have W:=congrArg Matrix.det H
  rw [Matrix.det_mul,Matrix.det_mul,E,mul_zero] at W
  exact (mul_ne_zero HC HD) W.symm

theorem det_nonzero_from_right_intertwine {I:Type*}[Fintype I][DecidableEq I]
    {D A C:Matrix I I ℂ}(H:A*D=D*C)(HD:D.det≠0)(HC:C.det≠0):A.det≠0:=by
  intro E
  have W:=congrArg Matrix.det H
  rw [Matrix.det_mul,Matrix.det_mul,E,zero_mul] at W
  exact (mul_ne_zero HD HC) W.symm

attribute [local irreducible] block twistedMatrix scale actualPairSlopes in
theorem actual_complementary_transverse_det_nonzero {ω:ℂ}(hω:IsPrimitiveRoot ω 3){k:ℕ}(hk:0<k)
    (b:Fin 2→ℂ)(B:∀a,b a≠0)(U:∀a,‖b a‖=1)(u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)
    (R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3))
    (P:∀i j a,0< -(actualPairSlopes b u v a i j).im):
    (block ω k (splitFugacity b) u v 1).det≠0∧(block ω k (splitFugacity b) u v 2).det≠0:=by
  have D : (Matrix.diagonal (scale 1 u v)).det≠0 := by
    rw [Matrix.det_diagonal]
    apply prod_ne_zero_iff.mpr
    intro i _
    cases i with
    | inl i=>unfold scale;exact pow_ne_zero 2 (nu i)
    | inr i=>unfold scale;exact pow_ne_zero 2 (mul_ne_zero one_ne_zero (nv i))
  have A : (twistedMatrix k (actualPairSlopes b u v) (twistPhase b)).det≠0 :=
    actual_twisted_matrix_det_nonzero hk (actualPairSlopes b u v) (twistPhase b) (twistPhase_unit b U) P
  have C : (twistedMatrix k (actualPairSlopes b u v) (fun a=>conj (twistPhase b a))).det≠0 :=
    actual_twisted_matrix_det_nonzero hk (actualPairSlopes b u v) (fun a=>conj (twistPhase b a))
      (fun a=>by rw [Complex.norm_conj];exact twistPhase_unit b U a) P
  constructor
  · exact det_nonzero_from_left_intertwine (I:=Fin N⊕Fin N)
      (D:=Matrix.diagonal (scale 1 u v)) (A:=block ω k (splitFugacity b) u v 1)
      (C:=twistedMatrix k (actualPairSlopes b u v) (twistPhase b))
      (complementary_first_similarity hω k b B U u v nu R) D A
  · exact det_nonzero_from_right_intertwine (I:=Fin N⊕Fin N)
      (D:=Matrix.diagonal (scale 1 u v)) (A:=block ω k (splitFugacity b) u v 2)
      (C:=twistedMatrix k (actualPairSlopes b u v) (fun a=>conj (twistPhase b a)))
      (complementary_second_similarity hω k b B U u v nu R) D C

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_complementary_transverse_det_nonzero
