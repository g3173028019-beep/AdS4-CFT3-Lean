import AdS4CFT3.TwistedABJMActualTripledComplementaryMatrixSimilarity

/-! # Exact determinant transport preserves the quantitative twist bound
The actual first/second character matrix similarities transport determinant
magnitudes exactly, not just invertibility. Their common concrete
Fin N node diagonal is nonzero for the real lifted coordinates. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block scale)
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false

theorem complementary_concrete_scale_det_ne_zero(u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0):
    (Matrix.diagonal (scale 1 u v)).det≠0:=by
  rw [Matrix.det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | inl i=>exact pow_ne_zero 2 (nu i)
  | inr i=>exact pow_ne_zero 2 (mul_ne_zero one_ne_zero (nv i))

attribute [local irreducible] block twistedMatrix scale actualPairSlopes in
theorem complementary_transverse_det_equal {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)
    (b:Fin 2→ℂ)(B:∀a,b a≠0)(U:∀a,‖b a‖=1)(u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)
    (R:∀i j,regular (powered 3 (splitFugacity b)) ((v j/u i)^3)):
    (block ω k (splitFugacity b) u v 1).det=(twistedMatrix k (actualPairSlopes b u v) (twistPhase b)).det∧
    (block ω k (splitFugacity b) u v 2).det=(twistedMatrix k (actualPairSlopes b u v) (fun a=>conj (twistPhase b a))).det:=by
  have D:=complementary_concrete_scale_det_ne_zero u v nu nv
  have E:=congrArg Matrix.det (complementary_first_similarity hω k b B U u v nu R)
  have F:=congrArg Matrix.det (complementary_second_similarity hω k b B U u v nu R)
  simp only [Matrix.det_mul] at E F
  exact ⟨mul_left_cancel₀ D (E.trans (mul_comm _ _)),mul_right_cancel₀ D (F.trans (mul_comm _ _))⟩

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.complementary_transverse_det_equal
