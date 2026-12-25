import AdS4CFT3.TwistedABJMActualTripledComplementaryGaugeChoice

/-! # Only the safe nonmatching physical pair survives the relative matrix difference
When δ_j≥0 choose p0, so the upper (i,j) difference equals (p0-p1)g1;
when δ_j<0 choose p1, it equals (p1-p0)g0. The lower opposite entry
has precisely the conjugate phase with the same upper-color choice.
Thus all error entries have norm ≤2C whenever only those safe pair
slopes at the prescribed upper-color side are bounded by C. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix TwistedEnergy
variable {N:ℕ}

def safePairBudget(g:PairSlopes N)(δ:Fin N→ℝ)(C:ℝ):Prop:=
    ∀i j,(0≤δ j→‖g 1 i j‖≤C)∧(δ j<0→‖g 0 i j‖≤C)

theorem phase_diff_norm_le_two(p q:ℂ)(P:‖p‖=1)(Q:‖q‖=1):‖p-q‖≤2:=by
  exact (norm_sub_le _ _).trans_eq (by rw [P,Q];norm_num)

theorem actual_gauge_error_entry(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(δ:Fin N→ℝ)
    {C:ℝ}(C0:0≤C)(B:safePairBudget g δ C)(i j:Fin N⊕Fin N):
    ‖(gaugeNeutralMatrix k g (wallColorPhase p δ)-twistedMatrix k g p) i j‖≤2*C:=by
  cases i with
  | inl i=>
    cases j with
    | inl j=>simp [gaugeNeutralMatrix,twistedMatrix,C0]
    | inr j=>
      simp only [Matrix.sub_apply,gaugeNeutralMatrix,twistedMatrix,Matrix.of_apply,wallColorPhase,Fin.sum_univ_two]
      split_ifs with H
      · rw [show p 0*(g 0 i j+g 1 i j)-(p 0*g 0 i j+p 1*g 1 i j)=(p 0-p 1)*g 1 i j by ring,norm_mul]
        exact mul_le_mul (phase_diff_norm_le_two _ _ (U 0) (U 1)) ((B i j).1 H) (norm_nonneg _) (by norm_num)
      · rw [show p 1*(g 0 i j+g 1 i j)-(p 0*g 0 i j+p 1*g 1 i j)=(p 1-p 0)*g 0 i j by ring,norm_mul]
        exact mul_le_mul (phase_diff_norm_le_two _ _ (U 1) (U 0)) ((B i j).2 (lt_of_not_ge H)) (norm_nonneg _) (by norm_num)
  | inr i=>
    cases j with
    | inl j=>
      simp only [Matrix.sub_apply,gaugeNeutralMatrix,twistedMatrix,Matrix.of_apply,wallColorPhase,Fin.sum_univ_two]
      split_ifs with H
      · rw [show -(conj (p 0)*(g 0 j i+g 1 j i))- -(conj (p 0)*g 0 j i+conj (p 1)*g 1 j i)=
          -(conj (p 0-p 1)*g 1 j i) by rw [map_sub];ring,norm_neg,norm_mul,Complex.norm_conj]
        exact mul_le_mul (phase_diff_norm_le_two _ _ (U 0) (U 1)) ((B j i).1 H) (norm_nonneg _) (by norm_num)
      · rw [show -(conj (p 1)*(g 0 j i+g 1 j i))- -(conj (p 0)*g 0 j i+conj (p 1)*g 1 j i)=
          -(conj (p 1-p 0)*g 0 j i) by rw [map_sub];ring,norm_neg,norm_mul,Complex.norm_conj]
        exact mul_le_mul (phase_diff_norm_le_two _ _ (U 1) (U 0)) ((B j i).2 (lt_of_not_ge H)) (norm_nonneg _) (by norm_num)
    | inr j=>simp [gaugeNeutralMatrix,twistedMatrix,C0]

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_gauge_error_entry
