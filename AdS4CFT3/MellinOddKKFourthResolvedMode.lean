import AdS4CFT3.MellinOddKKFourthModePredictor
/-!
# Four independent radial/angular response directions at two physical charges

At both measured sixth diagonals the missing primary violates the
unique three-mode Schur prediction: the residual is positive at p=3,
negative at p=47. This rules out *arbitrary* three-term separable
radial×spin descriptions of the real weighted primary response at these
charges. It does not count individual degenerate CFT operators.
-/
namespace AdS4CFT3.MellinOddKKFourthResolvedMode
open MellinOddKKFourthModePredictor (expected matrix rejects)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
open MellinOddKKResolvedMixingInvariants (regular)
noncomputable section

def defect (b:ℕ):ℚ:=MellinOddKKSixthTriangle.spin6 (oddCharge b)-expected b

theorem first:0<defect 0 :=by decide +kernel
theorem held_out:defect 22<0 :=by decide +kernel

theorem measured {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g) (which:b=0 ∨ b=22):
    g 3 3-(expected b:ℝ)=(defect b:ℝ) :=by
  rw [recovery (regular b) H];unfold defect;push_cast
  rcases which with rfl|rfl
  · rw [show oddCharge 0=3 by norm_num [oddCharge],MellinOddKKSixthPhysicalSlice.complete 3 3 (by decide)]
    rfl
  · rw [show oddCharge 22=47 by norm_num [oddCharge],MellinOddKKFifthCompleteMatch.sixth_held_out 3 3 (by decide)]
    rfl

theorem four_directions {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g) (which:b=0 ∨ b=22):
    (matrix g).rank=4 ∧ ¬∃(a:Matrix (Fin 4) (Fin 3) ℝ) (c:Matrix (Fin 3) (Fin 4) ℝ),matrix g=a*c :=by
  apply rejects H;intro equal
  have E:=measured H which;rw [equal,sub_self] at E
  have nz:defect b≠0:=by rcases which with rfl|rfl;exact first.ne';exact held_out.ne
  exact (show (defect b:ℝ)≠0 by exact_mod_cast nz) E.symm

theorem first_signed {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge 0) g):((expected 0):ℝ)<g 3 3:=by
  have h:=measured H (Or.inl rfl)
  have p:0<(defect 0:ℝ):=by exact_mod_cast first
  linarith

theorem held_out_signed {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge 22) g):g 3 3<((expected 22):ℝ):=by
  have h:=measured H (Or.inr rfl)
  have p:(defect 22:ℝ)<0:=by exact_mod_cast held_out
  linarith

#print axioms four_directions
end
end AdS4CFT3.MellinOddKKFourthResolvedMode
