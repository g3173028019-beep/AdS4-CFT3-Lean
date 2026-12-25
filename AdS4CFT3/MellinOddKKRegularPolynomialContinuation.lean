import AdS4CFT3.MellinOddKKRegularRationalDomain
import Mathlib.Algebra.Polynomial.Roots
/-!
# Unique rational continuation from the entire physical even ray

This uses an existing pole-free rational representation and a
second explicitly constructed fraction. Equality at *all*
regular even spins forces a polynomial cross-product identity,
so the new fraction is the same rational function on the
entire regular rational ray. No finite fit is involved.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Polynomial
open MellinOddKKRegularRationalDomain (RatOn)
noncomputable section

theorem rational_continuation (d:ℕ) (f:ℚ→ℚ) (P Q:ℚ[X])
    (F:RatOn (2*(d:ℚ)) f)
    (Q0:∀J:ℚ,2*(d:ℚ)≤J→Q.eval J≠0)
    (E:∀j:ℕ,d≤j→f ((2*j:ℕ):ℚ)=P.eval ((2*j:ℕ):ℚ)/Q.eval ((2*j:ℕ):ℚ)):
    ∀J:ℚ,2*(d:ℚ)≤J→f J=P.eval J/Q.eval J:=by
  rcases F with ⟨R,S,HS⟩
  have Z:R*Q-P*S=0:=by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let spin (n:ℕ):ℚ:=((2*(d+n):ℕ):ℚ)
    have I:Function.Injective spin:=by
      intro a b T
      unfold spin at T
      have H:2*(d+a)=2*(d+b):=by exact_mod_cast T
      omega
    apply (Set.infinite_range_of_injective I).mono
    intro J h
    obtain ⟨n,rfl⟩:=h
    have H:2*(d:ℚ)≤spin n:=by
      unfold spin
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) n]
    have e:=E (d+n) (by omega)
    change f (spin n)=_ at e
    have C: R.eval (spin n)*Q.eval (spin n)=P.eval (spin n)*S.eval (spin n):=
      (div_eq_div_iff (HS _ H).1 (Q0 _ H)).1 ((HS _ H).2.symm.trans e)
    change (R*Q-P*S).eval (spin n)=0
    simp only [eval_sub,eval_mul,C,sub_self]
  exact MellinOddKKRegularRationalDomain.certificate R S P Q HS
    (fun J H=>⟨Q0 J H,rfl⟩) (sub_eq_zero.mp Z)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
