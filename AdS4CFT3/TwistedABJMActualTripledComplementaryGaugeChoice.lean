import AdS4CFT3.TwistedABJMActualTripledComplementaryTwistedMatrix

/-! # Exact color-dependent unitary gauge of the neutral two-pair block
With p_j chosen per upper color to match its only possible near-wall
singular pair, the neutral block in that gauge has off-diagonal entries
h_j sum g and -conj h_i sum g. The diagonal is identical to the actual
twisted block. This is literal diagonal similarity, not a different
matrix model or a replacement of the physical edge kernel. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix TwistedEnergy
variable {N:ℕ}

def wallColorPhase(p:Fin 2→ℂ)(δ:Fin N→ℝ)(j:Fin N):ℂ:=if 0≤δ j then p 0 else p 1

theorem wallColorPhase_unit(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(δ:Fin N→ℝ)(j:Fin N):
    ‖wallColorPhase p δ j‖=1:=by unfold wallColorPhase;split_ifs <;>exact U _

def gaugeNeutralMatrix(k:ℕ)(g:PairSlopes N)(h:Fin N→ℂ):Matrix (Fin N⊕Fin N) (Fin N⊕Fin N) ℂ:=
  Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if a=b then (k:ℂ)-∑v:Fin N,∑s:Fin 2,g s a v else 0
  | .inl a,.inr b=>h b*(∑s:Fin 2,g s a b)
  | .inr a,.inl b=> -(conj (h a)*(∑s:Fin 2,g s b a))
  | .inr a,.inr b=>if a=b then (k:ℂ)+∑v:Fin N,∑s:Fin 2,g s v a else 0

def unitGaugeDiagonal(h:Fin N→ℂ):Matrix (Fin N⊕Fin N) (Fin N⊕Fin N) ℂ:=
  Matrix.diagonal (Sum.elim (fun _=>1) h)

theorem unitGaugeDiagonal_det_ne_zero(h:Fin N→ℂ)(H:∀i,‖h i‖=1):(unitGaugeDiagonal h).det≠0:=by
  rw [unitGaugeDiagonal,Matrix.det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | inl i=>exact one_ne_zero
  | inr i=>change h i≠0;exact norm_ne_zero_iff.mp (by rw [H i];exact one_ne_zero)

theorem gauge_neutral_matrix_intertwine(k:ℕ)(g:PairSlopes N)(h:Fin N→ℂ)(H:∀i,‖h i‖=1):
    twistedMatrix k g (fun _=>1)*unitGaugeDiagonal h=unitGaugeDiagonal h*gaugeNeutralMatrix k g h:=by
  ext i j
  rw [unitGaugeDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i=>
    cases j with
    | inl j=>simp [twistedMatrix,gaugeNeutralMatrix]
    | inr j=>simp [twistedMatrix,gaugeNeutralMatrix,mul_comm]
  | inr i=>
    cases j with
    | inl j=>
      have W:h i*conj (h i)=1:=by
        rw [mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,H i,one_pow,Complex.ofReal_one]
      simp only [twistedMatrix,gaugeNeutralMatrix,Matrix.of_apply,map_one,one_mul,Sum.elim_inl,Sum.elim_inr,mul_one]
      rw [mul_neg,←mul_assoc,W,one_mul]
    | inr j=>
      simp only [twistedMatrix,gaugeNeutralMatrix,Matrix.of_apply,Sum.elim_inr]
      by_cases E:i=j
      · subst j;rw [if_pos rfl,mul_comm]
      · rw [if_neg E,zero_mul,mul_zero]

theorem gauge_neutral_det_eq(k:ℕ)(g:PairSlopes N)(h:Fin N→ℂ)(H:∀i,‖h i‖=1):
    (gaugeNeutralMatrix k g h).det=(twistedMatrix k g (fun _=>1)).det:=by
  have D:=unitGaugeDiagonal_det_ne_zero h H
  have E:=congrArg Matrix.det (gauge_neutral_matrix_intertwine k g h H)
  simp only [Matrix.det_mul] at E
  exact mul_right_cancel₀ D (by rw [mul_comm (gaugeNeutralMatrix k g h).det];exact E.symm)

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.gauge_neutral_det_eq
