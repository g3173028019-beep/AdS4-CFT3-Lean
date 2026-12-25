import AdS4CFT3.MellinOddKKMixedLegBarnesMoment
/-!
# Barnes integration before the Mack composition sum

Each of the four real angular leg insertions is retained. The
zero-Taylor-order readout equals a product of four gamma ratios
(Barnes' first lemma); at positive Taylor order one finite overlap
recursion suffices. This is an identity of the existing finite
Mellin quadrature, not a postulated contour displacement. It also
applies with both same-side legs occupied.
-/
namespace AdS4CFT3.MellinOddKKFourLegBarnesProduct
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKMixedLegBarnesMoment (RisingBasis measure mixed wave first)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def legs (A:ℚ) (a b c e:ℕ):ℕ→ℚ:=fun m=>
  poch (A+m) a*poch (-(m:ℚ)) b*poch (-(m:ℚ)) c*poch (A+m) e

def barnes (A:ℚ) (a b c e:ℕ):ℚ:=
  poch A (a+b)*poch A (a+c)*poch A (e+b)*poch A (e+c)/poch (2*A) (a+b+c+e)

theorem symmetry (A:ℚ) (a b c e:ℕ):barnes A a b c e=barnes A b a e c:=by
  unfold barnes
  rw [show a+b+c+e=b+a+e+c by omega,show a+b=b+a by omega,
    show a+c=c+a by omega,show e+b=b+e by omega,show e+c=c+e by omega];ring

theorem raise_c {A:ℚ} (hA:0<A) (a b c e:ℕ):
    barnes A a b (c+1) e=barnes A a (b+1) c e+((c:ℚ)-b)*barnes A a b c e:=by
  let T:=poch (2*A) (a+b+c+e)
  have T0:T≠0:=(positive (by positivity) _).ne'
  have L:2*A+(a:ℚ)+b+c+e≠0:=by positivity
  unfold barnes
  rw [show a+b+(c+1)+e=(a+b+c+e)+1 by omega,show a+(b+1)+c+e=(a+b+c+e)+1 by omega]
  let U:=poch A (a+b);let V:=poch A (a+c);let W:=poch A (e+b);let X:=poch A (e+c)
  change U*((A+((a+c:ℕ):ℚ))*V)*W*((A+((e+c:ℕ):ℚ))*X)/((2*A+((a+b+c+e:ℕ):ℚ))*T)=
    ((A+((a+b:ℕ):ℚ))*U)*V*((A+((e+b:ℕ):ℚ))*W)*X/((2*A+((a+b+c+e:ℕ):ℚ))*T)+
      ((c:ℚ)-b)*(U*V*W*X/T)
  simp only [Nat.cast_add]
  rw [show 2*A+((a:ℚ)+b+c+e)=2*A+a+b+c+e by ring]
  field_simp [T0,L] <;> ring

theorem raise_e {A:ℚ} (hA:0<A) (a b c e:ℕ):
    barnes A a b c (e+1)=barnes A (a+1) b c e+((e:ℚ)-a)*barnes A a b c e:=by
  rw [symmetry A a b c (e+1),symmetry A (a+1) b c e,symmetry A a b c e]
  exact raise_c hA b a e c

theorem leg_c (A:ℚ) (a b c e:ℕ):
    legs A a b (c+1) e=legs A a (b+1) c e+((c:ℚ)-b) • legs A a b c e:=by
  funext m;change _=_+((c:ℚ)-b)*_
  simp only [legs,poch,Pi.add_apply];ring

theorem leg_e (A:ℚ) (a b c e:ℕ):
    legs A a b c (e+1)=legs A (a+1) b c e+((e:ℚ)-a) • legs A a b c e:=by
  funext m;change _=_+((e:ℚ)-a)*_
  simp only [legs,poch,Pi.add_apply];ring

theorem three {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (n a b c:ℕ)
    (bound:a+b+c≤J):measure A n J (legs A a b c 0)=barnes A a b c n/n.factorial:=by
  induction c generalizing b with
  | zero=>
    have H:legs A a b 0 0=wave A a b:=by funext m;simp [legs,wave,poch]
    rw [H,first hA basis n a b (by omega)]
    unfold mixed barnes
    rw [show a+b+0+n=n+a+b by omega]
    simp only [Nat.add_zero];ring
  | succ c ih=>
    rw [leg_c,map_add,map_smul,smul_eq_mul,ih (b+1) (by omega),ih b (by omega),
      raise_c hA a b c n];ring

/-- Same-side overlap: do not add the upper shifts as if the two
Pochhammers were successively translated gamma functions. -/
def foldLeg (A:ℚ) (n b c:ℕ):(e a:ℕ)→ℚ
  | 0,a=>barnes A a b c n/n.factorial
  | e+1,a=>foldLeg A n b c e (a+1)+((e:ℚ)-a)*foldLeg A n b c e a

theorem four {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (n a b c e:ℕ)
    (bound:a+b+c+e≤J):measure A n J (legs A a b c e)=foldLeg A n b c e a:=by
  induction e generalizing a with
  | zero=>exact three hA basis n a b c (by omega)
  | succ e ih=>
    rw [leg_e,map_add,map_smul,smul_eq_mul,ih (a+1) (by omega),ih a (by omega),foldLeg]

theorem scalar {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (a b c e:ℕ)
    (bound:a+b+c+e≤J):measure A 0 J (legs A a b c e)=barnes A a b c e:=by
  induction e generalizing a with
  | zero=>simpa using three hA basis 0 a b c (by omega)
  | succ e ih=>rw [leg_e,map_add,map_smul,smul_eq_mul,ih (a+1) (by omega),ih a (by omega),raise_e hA]

#print axioms four
#print axioms scalar
end
end AdS4CFT3.MellinOddKKFourLegBarnesProduct
