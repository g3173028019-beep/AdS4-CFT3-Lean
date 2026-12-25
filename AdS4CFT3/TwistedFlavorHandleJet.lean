import AdS4CFT3.TwistedFlavorJet
import AdS4CFT3.TwistedFlavorHandleShape
/-! # Explicit finite algebraic sensitivity of the flavored twisted handle
One formula evaluates over complex fields and over complex dual numbers.
At regular base arguments its nilpotent component is the derivative,
rather than an assumed response coefficient. Jacobi's trace formula for
the full finite matrix is available as Tracks.det_vel. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Matrix
section Formulas
variable {K:Type*}[CommRing K][Inv K]
def tNum (c B r:K):K:=(1-c*r)^2-2*c*r*B
def tDen (c A r:K):K:=(c-r)^2-2*c*r*A
def tNp (c B r:K):K:= -2*c*(1-c*r)-2*c*B
def tDp (c A r:K):K:= -2*(c-r)-2*c*A
def tScore (c A B r:K):K:=r*(tNp c B r*(tNum c B r)⁻¹-tDp c A r*(tDen c A r)⁻¹)
def tMatter (c A B x y:K):K:=((y-c*x)^2-2*c*x*y*A)*((x-c*y)^2-2*c*x*y*B)
def tCart {N:ℕ}(z:Cartan N→K):K:=∏i:Fin N,(z (low i)*z (high i))^N
def tVec {N:ℕ}(z:Cartan N→K)(i j:Fin N):K:=if i=j then 1 else
  (1-z (low j)*(z (low i))⁻¹)*(1-z (high j)*(z (high i))⁻¹)
def tDivisor {N:ℕ}(z:Cartan N→K):K:=tCart z*(∏i,∏j,tVec z i j)
def tJac {N:ℕ}(k:K)(g:Fin N→Fin N→K):Matrix (Cartan N) (Cartan N) K:=fun u v=>match u,v with
  | .inl i,.inl j=>if i=j then k-∑l,g i l else 0
  | .inl i,.inr j=>g i j
  | .inr j,.inl i=> -g i j
  | .inr j,.inr l=>if j=l then k+∑i,g i j else 0
def algebraicHandle {N:ℕ}(k:ℕ)(c A B:K)(z:Cartan N→K):K:=
  (-1:K)^(N^2)*(tJac (k:K) (fun i j=>tScore c A B (z (high j)*(z (low i))⁻¹))).det^2*
  (∏i,∏j,tMatter c A B (z (low i)) (z (high j)))*((tDivisor z)^2)⁻¹
end Formulas
theorem divisor_complex {N:ℕ}(z:Point N):tDivisor z=denominator z:=by
  unfold tDivisor denominator tCart cartanAt;congr 1
theorem algebraic_complex {N:ℕ}(k:ℕ)(A B:ℂ)(z:Point N):algebraicHandle k I A B z=sHandle k A B z:=by
  unfold algebraicHandle sHandle;rw [divisor_complex]
  have g:(fun i j=>tScore I A B (z (high j)*(z (low i))⁻¹))=sG A B z:=by
    funext i j;simp only [tScore,tNp,tDp,tNum,tDen,sG,sScore,sNp,sDp,sN,sD,div_eq_mul_inv]
  rw [g,div_eq_mul_inv];rfl
private theorem twoTrack:Tracks (fun _=>2) (2:Jt):=by simpa only [one_add_one_eq_two] using Tracks.one.add Tracks.one
theorem tracks_score {A B r:ℂ→ℂ}{a b d:Jt}(hA:Tracks A a)(hB:Tracks B b)(hr:Tracks r d)
    (hn:sN (B 0) (r 0)≠0)(hd:sD (A 0) (r 0)≠0):
    Tracks (fun t=>tScore I (A t) (B t) (r t)) (tScore (algebraMap ℂ Jt I) a b d):=by
  let i:=Tracks.constant I;let two:=twoTrack
  have N:=(((Tracks.one.sub (i.mul hr)).pow 2).sub (((two.mul i).mul hr).mul hB))
  have D:=(((i.sub hr).pow 2).sub (((two.mul i).mul hr).mul hA))
  have n:=((((two.neg.mul i).mul (Tracks.one.sub (i.mul hr)))).sub ((two.mul i).mul hB))
  have e:=((two.neg.mul (i.sub hr)).sub ((two.mul i).mul hA))
  exact hr.mul ((n.mul (N.inv hn)).sub (e.mul (D.inv hd)))
theorem tracks_matter {A B x y:ℂ→ℂ}{a b d e:Jt}(hA:Tracks A a)(hB:Tracks B b)(hx:Tracks x d)(hy:Tracks y e):
    Tracks (fun t=>tMatter I (A t) (B t) (x t) (y t)) (tMatter (algebraMap ℂ Jt I) a b d e):=by
  let i:=Tracks.constant I;let q:=((twoTrack.mul i).mul hx).mul hy
  exact (((hy.sub (i.mul hx)).pow 2).sub (q.mul hA)).mul (((hx.sub (i.mul hy)).pow 2).sub (q.mul hB))
theorem tracks_jac {N:ℕ}(k:ℕ)(g:ℂ→Fin N→Fin N→ℂ)(v:Fin N→Fin N→Jt)(T:∀i j,Tracks (fun t=>g t i j) (v i j))(u w:Cartan N):
    Tracks (fun t=>tJac k (g t) u w) (tJac (k:Jt) v u w):=by
  have C:Tracks (fun _=>(k:ℂ)) (k:Jt):=by simpa only [map_natCast] using Tracks.constant (k:ℂ)
  cases u with
  | inl i=>cases w with
    | inl j=>
      by_cases h:i=j
      · simpa only [tJac,if_pos h] using C.sub (Tracks.sum univ (fun j t=>g t i j) (v i) (fun j _=>T i j))
      · simpa only [tJac,if_neg h] using Tracks.zero
    | inr j=>exact T i j
  | inr j=>cases w with
    | inl i=>exact (T i j).neg
    | inr l=>
      by_cases h:j=l
      · simpa only [tJac,if_pos h] using C.add (Tracks.sum univ (fun i t=>g t i j) (fun i=>v i j) (fun i _=>T i j))
      · simpa only [tJac,if_neg h] using Tracks.zero
theorem tracks_divisor {N:ℕ}(z:ℂ→Point N)(d:Cartan N→Jt)(T:∀u,Tracks (fun t=>z t u) (d u))(nz:∀u,z 0 u≠0):
    Tracks (fun t=>tDivisor (z t)) (tDivisor d):=by
  have cart:Tracks (fun t=>tCart (z t)) (tCart d):=by
    apply Tracks.prod;intro i _;exact ((T (low i)).mul (T (high i))).pow N
  have V(i j:Fin N):Tracks (fun t=>tVec (z t) i j) (tVec d i j):=by
    by_cases h:i=j
    · simpa [tVec,h] using Tracks.one
    · simp only [tVec,if_neg h]
      exact (Tracks.one.sub ((T _).mul ((T _).inv (nz _)))).mul (Tracks.one.sub ((T _).mul ((T _).inv (nz _))))
  exact cart.mul (Tracks.prod univ _ _ (fun i _=>Tracks.prod univ _ _ (fun j _=>V i j)))
theorem tracks_handle {N:ℕ}(k:ℕ)(A B:ℂ→ℂ)(z:ℂ→Point N)(a b:Jt)(d:Cartan N→Jt)
    (hA:Tracks A a)(hB:Tracks B b)(T:∀u,Tracks (fun t=>z t u) (d u))(nz:∀u,z 0 u≠0)
    (n:∀i j:Fin N,sN (B 0) (z 0 (high j)/z 0 (low i))≠0)
    (e:∀i j:Fin N,sD (A 0) (z 0 (high j)/z 0 (low i))≠0)(den:denominator (z 0)≠0):
    Tracks (fun t=>sHandle k (A t) (B t) (z t)) (algebraicHandle k (algebraMap ℂ Jt I) a b d):=by
  let G:=fun t (i j:Fin N)=>tScore I (A t) (B t) (z t (high j)*(z t (low i))⁻¹)
  let V:=fun (i j:Fin N)=>tScore (algebraMap ℂ Jt I) a b (d (high j)*(d (low i))⁻¹)
  have g(i j:Fin N):Tracks (fun t=>G t i j) (V i j):=tracks_score hA hB ((T _).mul ((T _).inv (nz _))) (n i j) (e i j)
  have J:=Tracks.det (fun t=>tJac k (G t)) (tJac (k:Jt) V) (tracks_jac k G V g)
  have D:=tracks_divisor z d T nz
  have d0:(tDivisor (z 0))^2≠0:=by rw [divisor_complex];exact pow_ne_zero _ den
  have M:=Tracks.prod univ _ _ (fun (i:Fin N) _=>Tracks.prod univ _ _ (fun (j:Fin N) _=>tracks_matter hA hB (T (low i)) (T (high j))))
  have H:=(((((Tracks.one.neg).pow (N^2)).mul (J.pow 2)).mul M).mul ((D.pow 2).inv d0))
  simpa only [←algebraic_complex,algebraicHandle,G,V] using H
#print axioms tracks_handle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
