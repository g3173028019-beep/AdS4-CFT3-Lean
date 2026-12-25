import AdS4CFT3.MellinOddRRAllOddRegularSolveRationality
import AdS4CFT3.MellinOddRRAllOddRegularTreeRationality
import Mathlib.Algebra.Polynomial.Roots
/-!
# Exact polynomial certificate for the independent physical optical shell

At each actual odd shell r the independent RR loop coefficient
and independent charge-resolved CFT tree prediction have
polynomial numerator/denominator representations on J≥2r,
with denominators proved nonzero on the entire ray. Equality
of their cross-products is *equivalent* to matching every
regular even spin: necessity uses infinitely many genuine
even-spin values, not a finite fit. The complete all-spin
physical shell is then precisely this polynomial identity
plus the finitely many genuine clipped l<r optical identities.
No all-order polynomial identity is asserted from the six
already verified consecutive shells.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularPolynomialCertificate
open Polynomial
open MellinOddKKRegularRationalDomain
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddKKRegularSpinRationalSpectrum (head)
open MellinOddRRAllOddRegularSpinRationalCriterion (relativeTree)
open MellinOddRRAllOddRegularSpinRationalSolve (coefficient)
noncomputable section

def loop (r:ℕ) (J:ℚ):ℚ:=coefficient r J
def cut (r:ℕ) (J:ℚ):ℚ:=head 3 J r*relativeTree r J

theorem loop_rat (r:ℕ):RatOn (2*(r:ℚ)) (loop r):=
  MellinOddRRAllOddRegularSolveRationality.coefficient_rat r

theorem cut_rat (r:ℕ):RatOn (2*(r:ℚ)) (cut r):=
  mul (restrict (MellinOddKKRegularSpectrumRationality.head_rat (p:=3) (by norm_num) r)
    (by positivity)) (MellinOddRRAllOddRegularTreeRationality.tree_rat r)

def Represents (r:ℕ) (f:ℚ→ℚ) (P Q:ℚ[X]):Prop:=
    ∀J:ℚ,2*(r:ℚ)≤J→Q.eval J≠0 ∧ f J=P.eval J/Q.eval J

theorem regular_iff (r:ℕ) (P Q R S:ℚ[X])
    (F:Represents r (loop r) P Q) (G:Represents r (cut r) R S):
    (∀l:ℕ,r≤l→solve r l=prediction r l) ↔P*S=R*Q:=by
  constructor
  · intro optical
    have E:(P*S-R*Q)=0:=by
      apply Polynomial.eq_zero_of_infinite_isRoot
      let evenSpin (n:ℕ):ℚ:=((2*(r+n):ℕ):ℚ)
      have Inj:Function.Injective evenSpin:=by
        intro a b H
        unfold evenSpin at H
        have E:2*(r+a)=2*(r+b):=by exact_mod_cast H
        omega
      apply (Set.infinite_range_of_injective Inj).mono
      intro J H
      obtain ⟨n,rfl⟩:=H
      have L:r≤r+n:=by omega
      have B:2*(r:ℚ)≤evenSpin n:=by unfold evenSpin;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) n]
      have f:=F (evenSpin n) B
      have g:=G (evenSpin n) B
      have V:loop r (evenSpin n)=cut r (evenSpin n):=
        (MellinOddRRAllOddRegularSpinRationalCriterion.optical_iff r (r+n) L).1 (optical _ L)
      rw [f.2,g.2] at V
      have T: P.eval (evenSpin n)*S.eval (evenSpin n)=
          R.eval (evenSpin n)*Q.eval (evenSpin n):=(div_eq_div_iff f.1 g.1).1 V
      change (P*S-R*Q).eval (evenSpin n)=0
      simp only [eval_sub,eval_mul,T,sub_self]
    exact sub_eq_zero.mp E
  · intro H l L
    apply (MellinOddRRAllOddRegularSpinRationalCriterion.optical_iff r l L).2
    have B:2*(r:ℚ)≤((2*l:ℕ):ℚ):=by
      have R:(r:ℚ)≤l:=by exact_mod_cast L
      push_cast;linarith
    exact certificate P Q R S F G H _ B

theorem shell_iff (r:ℕ) (P Q R S:ℚ[X])
    (F:Represents r (loop r) P Q) (G:Represents r (cut r) R S):
    (∀l:ℕ,solve r l=prediction r l) ↔
      P*S=R*Q ∧
      ∀l:Fin r,MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l.val=
        MellinOddKKAllDepthRelativePrimary.headRatio 3 r (2*l.val)*
          MellinOddRRAllOddAllDepthRelativeTree.relative r l.val:=by
  constructor
  · intro H
    refine ⟨(regular_iff r P Q R S F G).1 (fun l _=>H l),?_⟩
    intro l
    exact (MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff r l.val).1 (H l.val)
  · rintro ⟨H,C⟩ l
    by_cases L:r≤l
    · exact (regular_iff r P Q R S F G).2 H l L
    · exact (MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff r l).2 (C ⟨l,by omega⟩)

theorem physical_certificate (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (r:ℕ):
    ∃P Q R S:ℚ[X],Represents r (loop r) P Q ∧Represents r (cut r) R S ∧
      ((∀l:ℕ,g r l=prediction r l) ↔
      P*S=R*Q ∧
      ∀l:Fin r,MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l.val=
        MellinOddKKAllDepthRelativePrimary.headRatio 3 r (2*l.val)*
          MellinOddRRAllOddAllDepthRelativeTree.relative r l.val):=by
  rcases loop_rat r with ⟨P,Q,F⟩
  rcases cut_rat r with ⟨R,S,G⟩
  refine ⟨P,Q,R,S,F,G,?_⟩
  simp_rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E r]
  exact shell_iff r P Q R S F G

#print axioms regular_iff
#print axioms physical_certificate
end
end AdS4CFT3.MellinOddRRAllOddRegularPolynomialCertificate
