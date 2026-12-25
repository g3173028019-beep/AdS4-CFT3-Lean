import AdS4CFT3.MellinOddKKScalarTopRoot
import AdS4CFT3.MellinOddKKTopRootNegativeBeta
/-!
# Exact signed rising ratio at the top-isolating root

Every descending endpoint of a surviving outer marker is shared
with the highest-wave denominator. Cancelling it leaves the
signed beta moment (α)_j/(2α)_j, where α=1−A−d−J.
The denominator cannot vanish at any physical A>1/2.
-/
namespace AdS4CFT3.MellinOddKKTopRootSignedRatio
open Finset
open MellinOddKKScalarTopRoot (falling scalar)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKPrimaryAngularNormalization (reflected)
noncomputable section

theorem falling_negative (x:ℚ) (n:ℕ):falling x n=(-1:ℚ)^n*poch (-x) n:=by
  induction n with
  | zero=>simp [falling,poch]
  | succ n ih=>rw [falling,ih,poch,pow_succ];ring

theorem falling_rising (x:ℚ) (n:ℕ):falling x n=poch (x-n+1) n:=by
  rw [falling_negative]
  rw [show x-n+1=1-(-x)-n by ring,reflected]

theorem append (x:ℚ) (a b:ℕ):falling x (a+b)=falling x a*falling (x-a) b:=by
  induction b with
  | zero=>simp [falling]
  | succ b ih=>rw [←Nat.add_assoc,falling,ih,falling];push_cast;ring

theorem nonzero {x:ℚ} (h:x<0) (n:ℕ):falling x n≠0:=by
  induction n with
  | zero=>simp [falling]
  | succ n ih=>rw [falling];exact mul_ne_zero ih (by have:=Nat.cast_nonneg (α:=ℚ) n;linarith)

def alpha (A:ℚ) (J d:ℕ):ℚ:=1-A-d-J

theorem ratio {A:ℚ} (hA:1/2<A) (J d j:ℕ) (hj:j≤min J (2*d)):
    let s:=J-2*d;let e:=J-s;let x:=1-2*(A+d+s)-(e:ℚ)
    falling x (J-j-s)*poch (A+d+s+x) j/falling x e=
      poch (alpha A J d) j/poch (2*alpha A J d) j:=by
  let s:=J-2*d;let e:=J-s;let x:ℚ:=1-2*(A+d+s)-(e:ℚ)
  have E:e=min J (2*d):=by unfold e s;omega
  have j0:j≤e:=by rw [E];exact hj
  have R:(e:ℚ)=J-s:=by unfold e;rw [Nat.cast_sub (by unfold s;omega)]
  have V:(s:ℚ)≤J:=by unfold s;exact_mod_cast (show J-2*d≤J by omega)
  have X:x<0:=by unfold x;linarith [Nat.cast_nonneg (α:=ℚ) d,Nat.cast_nonneg (α:=ℚ) s,Nat.cast_nonneg (α:=ℚ) e]
  have P:A+d+s+x=alpha A J d:=by unfold x alpha;rw [R];ring
  have Q:x-((e-j:ℕ):ℚ)-j+1=2*alpha A J d:=by
    rw [Nat.cast_sub j0]
    unfold x alpha;rw [R];ring
  change falling x (J-j-s)*poch (A+d+s+x) j/falling x e=_
  rw [show J-j-s=e-j by unfold e;omega,P,
    ←show e-j+j=e by omega,append x (e-j) j,falling_rising (x-((e-j:ℕ):ℚ)) j,Q]
  have F:falling x (e-j)≠0:=nonzero X _
  have D:poch (2*alpha A J d) j≠0:=by
    rw [←Q,←falling_rising]
    exact nonzero (by have:=Nat.cast_nonneg (α:=ℚ) (e-j);linarith) _
  field_simp [F,D]
  rw [show e-j+j-j=e-j by omega]
  ring

theorem exact {A:ℚ} (hA:1/2<A) (J d:ℕ):
    scalar A J d=(-1:ℚ)^J*∑j∈range (min J (2*d)+1),coeff J d j A*
      poch (alpha A J d) j/poch (2*alpha A J d) j:=by
  unfold scalar
  dsimp only
  simp only [mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl;intro j hj
  have H:j≤min J (2*d):=by have:=mem_range.mp hj;omega
  have T:=ratio hA J d j H
  dsimp only at T
  let s:=J-2*d
  let e:=J-s
  let x:ℚ:=1-2*(A+d+s)-(e:ℚ)
  change coeff J d j A*falling x (J-j-s)*(poch (A+d+s+x) j/falling x e)=_
  calc
    _=coeff J d j A*(falling x (J-j-s)*poch (A+d+s+x) j/falling x e):=by ring
    _=_:=by
      change coeff J d j A*(falling x (J-j-s)*poch (A+d+s+x) j/falling x e)=_
      rw [ratio hA J d j H]

#print axioms exact
end
end AdS4CFT3.MellinOddKKTopRootSignedRatio
