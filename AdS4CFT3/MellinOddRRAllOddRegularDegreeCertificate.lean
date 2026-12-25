import AdS4CFT3.MellinOddRRAllOddRegularPolynomialCertificate
/-!
# Degree-bounded exact certificate for a regular physical optical shell

A finite evaluation certificate is sound only after an explicit
polynomial degree bound and the nonvanishing physical denominator
proof have been supplied. Exactly N+1 distinct regular physical
even spins then characterize a cross-product polynomial of
degree ≤N. This theorem does not check any sample, infer a
degree bound from observations, or assume the optical equality.
It permits a future rigorous finite verification if that
method is preferable to a direct symbolic polynomial identity.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularDegreeCertificate
open Polynomial
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddRegularPolynomialCertificate (Represents loop cut regular_iff shell_iff)
noncomputable section

theorem finite_iff (r N:ℕ) (P Q R S:ℚ[X])
    (F:Represents r (loop r) P Q) (G:Represents r (cut r) R S)
    (D:(P*S-R*Q).natDegree≤N):
    (∀l:ℕ,r≤l→solve r l=prediction r l) ↔
      ∀n:Fin (N+1),solve r (r+n.val)=prediction r (r+n.val):=by
  constructor
  · intro H n
    exact H _ (by omega)
  · intro samples
    apply (regular_iff r P Q R S F G).2
    have E:P*S-R*Q=0:=by
      let points (n:Fin (N+1)):ℚ:=((2*(r+n.val):ℕ):ℚ)
      have I:Function.Injective points:=by
        intro a b H
        unfold points at H
        have T:2*(r+a.val)=2*(r+b.val):=by exact_mod_cast H
        exact Fin.ext (by omega)
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P*S-R*Q) I
      · intro n
        have L:r≤r+n.val:=by omega
        have B:2*(r:ℚ)≤points n:=by unfold points;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) n.val]
        have f:=F (points n) B
        have g:=G (points n) B
        have V:loop r (points n)=cut r (points n):=
          (MellinOddRRAllOddRegularSpinRationalCriterion.optical_iff r (r+n.val) L).1 (samples n)
        rw [f.2,g.2] at V
        have T:= (div_eq_div_iff f.1 g.1).1 V
        simp only [eval_sub,eval_mul,T,sub_self]
      · simpa using Nat.lt_succ_of_le D
    exact sub_eq_zero.mp E

theorem full_finite_iff (r N:ℕ) (P Q R S:ℚ[X])
    (F:Represents r (loop r) P Q) (G:Represents r (cut r) R S)
    (D:(P*S-R*Q).natDegree≤N):
    (∀l:ℕ,solve r l=prediction r l) ↔
      (∀n:Fin (N+1),solve r (r+n.val)=prediction r (r+n.val)) ∧
      (∀l:Fin r,solve r l.val=prediction r l.val):=by
  constructor
  · intro H
    exact ⟨fun n=>H _,fun l=>H _⟩
  · rintro ⟨H,C⟩ l
    by_cases L:r≤l
    · exact (finite_iff r N P Q R S F G D).2 H l L
    · exact C ⟨l,by omega⟩

#print axioms finite_iff
end
end AdS4CFT3.MellinOddRRAllOddRegularDegreeCertificate
