import AdS4CFT3.MellinOddKKDescendantColumnProfile
/-!
# The genuine four-leg descendant term with its nonconstant column profile

Each reversed Mack ladder has length J−r−k and complementary
positive denominator (A)_{r+k}. Comparing that denominator with the
Dirichlet denominator (A+d)_k produces the measured column profile
of degree 2(d−r). This records the full magnitude, w-leg signs, and
integer common-denominator power, not just a proportionality.
-/
namespace AdS4CFT3.MellinOddKKDescendantFourLegFactor
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKIntegerAngular (term core multinomial ladder_cast)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append reversed)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKDescendantColumnProfile (complementary profile)
noncomputable section

theorem row {u:ℚ} (hu:0<u) (r s t:ℕ):
    poch u (r+s)*poch u (r+t)=
      poch u r^2*poch ((u+r)+(u+r)) (s+t)*B (u+r) (u+r) s t:=by
  rw [append u r s,append u r t];unfold B
  have U:0<u+(r:ℚ):=by positivity
  have H:poch ((u+r)*2) (s+t)≠0:=(positive (by positivity) _).ne'
  rw [show (u+r)+(u+r)=(u+r)*2 by ring]
  field_simp [H] <;> ring

theorem pair {A:ℚ} (hA:0<A) (J d r m a c:ℕ) (h:r+(a+c)≤J):
    poch (1-A-J) (J-r-(a+c))*poch (A+d+m) a*poch (-(m:ℚ)) c=
      (-1:ℚ)^(J-r-(a+c))*(poch A J/poch A r)*
        B (A+d+m) (-(m:ℚ)) a c*(poch (A+d) (a+c)/poch (A+r) (a+c)):=by
  have h1:0<A+(d:ℚ):=by positivity
  have h2:0<A+(r:ℚ):=by positivity
  have H:poch (A+d) (a+c)≠0:=(positive h1 _).ne'
  have R:poch A r≠0:=(positive hA _).ne'
  have K:poch (A+r) (a+c)≠0:=(positive h2 _).ne'
  rw [reversed hA (by omega:J-r-(a+c)≤J),show J-(J-r-(a+c))=r+(a+c) by omega,append A r (a+c)]
  unfold B;rw [show A+d+m+ -(m:ℚ)=A+d by ring]
  field_simp [H,R,K] <;> ring

def scale (u A:ℚ) (J r:ℕ):ℚ:=2^(3*J-2*r)*poch u r^2*
  poch ((u+r)+(u+r)) (J-2*r)*(poch A J/poch A r)^2

def weights (T P v:ℚ) (a b c e:ℕ):ℚ:=
  (-1:ℚ)^(b+c)*B T T (a+b) (c+e)*B P v a c*B P v e b

def raw (u A:ℚ) (J d m r a b c e:ℕ):ℚ:=
  (-1:ℚ)^(a+e)*
    (poch u (r+(a+b))*poch u (r+(c+e)))*
    (poch (1-A-J) (J-r-(a+c))*poch (A+d+m) a*poch (-(m:ℚ)) c)*
    (poch (1-A-J) (J-r-(e+b))*poch (A+d+m) e*poch (-(m:ℚ)) b)

theorem stripped (V:ℤ) (J d m r a b c e:ℕ)
    (hr:2*r≤J) (N:a+b+c+e=J-2*r):
    (term V J d m r a b c e:ℚ)=
      (2:ℚ)^(3*J-2*r)*(multinomial (J-2*r) a b c:ℚ)*
        raw (((V:ℚ)-1)/2) ((V:ℚ)/2) J d m r a b c e:=by
  unfold term core raw
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,ladder_cast]
  push_cast
  rw [show J-r-a-b=r+(c+e) by omega,show J-r-c-e=r+(a+b) by omega,
    show J-r-a-c=J-r-(a+c) by omega,show J-r-b-e=J-r-(e+b) by omega,
    show (2-(V:ℚ)-2*J)/2=1-(V:ℚ)/2-J by ring,
    show ((V:ℚ)+2*d+2*m)/2=(V:ℚ)/2+d+m by ring,show (-2*(m:ℚ))/2= -(m:ℚ) by ring]
  rw [show 3*J-2*r=(r+(c+e))+(r+(a+b))+(J-r-(a+c))+(J-r-(e+b))+a+b+c+e by omega]
  simp only [pow_add];ring

theorem relative {u A:ℚ} (hu:0<u) (hA:0<A) (J d m r a b c e:ℕ)
    (hr:2*r≤J) (rd:r≤d) (N:a+b+c+e=J-2*r):
    (2:ℚ)^(3*J-2*r)*raw u A J d m r a b c e=
      scale u A J r*weights (u+r) (A+d+m) (-(m:ℚ)) a b c e*
        profile (A+r) (J-2*r) (d-r) (a+c):=by
  have S:(-1:ℚ)^(a+e)*(-1)^(J-r-(a+c))*(-1)^(J-r-(e+b))=(-1)^(b+c):=by
    rw [←pow_add,←pow_add,show a+e+(J-r-(a+c))+(J-r-(e+b))=2*(a+e+r)+(b+c) by omega,
      pow_add,pow_mul];norm_num
  have W:=complementary (z:=A+r) (by positivity) (J-2*r) (d-r) (a+c) (by omega)
  rw [Nat.cast_sub rd,show A+r+((d:ℚ)-r)=A+d by ring,show J-2*r-(a+c)=e+b by omega] at W
  unfold raw scale weights
  rw [row hu,pair hA J d r m a c (by omega),pair hA J d r m e b (by omega),
    show a+b+(c+e)=J-2*r by omega,←W,←S]
  ring

theorem actual {V:ℤ} (hV:1<V) (J d m r a b c e:ℕ)
    (hr:2*r≤J) (rd:r≤d) (N:a+b+c+e=J-2*r):
    let u:=((V:ℚ)-1)/2;let A:=(V:ℚ)/2
    (term V J d m r a b c e:ℚ)=scale u A J r*
      ((multinomial (J-2*r) a b c:ℚ)*weights (u+r) (A+d+m) (-(m:ℚ)) a b c e*
        profile (A+r) (J-2*r) (d-r) (a+c)):=by
  have hv:1<(V:ℚ):=by exact_mod_cast hV
  dsimp only
  rw [stripped _ _ _ _ _ _ _ _ _ hr N]
  have R:=relative (u:=((V:ℚ)-1)/2) (A:=(V:ℚ)/2) (by linarith) (by linarith)
    J d m r a b c e hr rd N
  linear_combination (multinomial (J-2*r) a b c:ℚ)*R

#print axioms actual
end
end AdS4CFT3.MellinOddKKDescendantFourLegFactor
