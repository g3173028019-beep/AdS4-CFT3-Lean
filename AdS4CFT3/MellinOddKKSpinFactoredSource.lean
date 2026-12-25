import AdS4CFT3.MellinOddKKClosedProjectedRecurrence
import AdS4CFT3.MellinOddKKCollinearDirectIncoming
/-!
# Common leading angular weight of every physical radial Ward source

At fixed radial q, write A=a₀(p)+q and x=A−1/2. The source
denominator c=x+t has t=q−k between zero and q. Dividing the
exact dual pole projection by the leading collinear weight
cancels all rising products of spin-length n. The remaining
ratio uses only t factors, with no expansion around large spin.
This is useful for analytic fixed-radial spectra and future
higher-twist certificates.
-/
namespace AdS4CFT3.MellinOddKKSpinFactoredSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCollinearDirectIncoming (weight duplicate)
open MellinOddKKClosedSourceProjection (answer)
open MellinOddKKChargeReadout (a₀ B₀ residue₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
noncomputable section

def ratio (x:ℚ) (t n:ℕ):ℚ:=
  poch (x-t) t*poch x t/(x*poch (x+n-t) t*poch (x+n+1) t)

theorem shifted {x:ℚ} {t:ℕ} (h:(t:ℚ)<x) (n:ℕ):
    poch (x-t) n*poch (x+n-t) t=poch (x-t) t*poch x n:=by
  calc
    _=poch (x-t) (n+t):=by rw [append,show x+(n:ℚ)-t=x-t+n by ring]
    _=poch (x-t) (t+n):=by rw [Nat.add_comm n t]
    _=_:=by rw [append,show x-(t:ℚ)+t=x by ring]

theorem high_shift (x:ℚ) (t n:ℕ):
    x*poch (x+1) n*poch (x+n+1) t=poch x t*poch (x+t) (n+1):=by
  have E:poch x (n+1)=x*poch (x+1) n:=by
    simpa only [show 1+n=n+1 by omega,Nat.cast_one,
      show poch x 1=x by simp [poch]] using append x 1 n
  rw [←E,show x+(n:ℚ)+1=x+((n+1:ℕ):ℚ) by push_cast;ring,←append,
      ←append,Nat.add_comm]

theorem pole {x:ℚ} {t:ℕ} (h:(t:ℚ)<x) (l:ℕ):
    answer (x+1/2) (x+t) (2*l)=weight (x+1/2) (2*l)*ratio x t (2*l):=by
  let n:=2*l
  have x0:0<x:=by linarith [Nat.cast_nonneg (α:=ℚ) t]
  have xn:0<x+(n:ℚ)-t:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  have p1:poch x n≠0:=(positive x0 _).ne'
  have p2:poch (x+1/2) n≠0:=(positive (by linarith) _).ne'
  have p3:poch (x+1) n≠0:=(positive (by linarith) _).ne'
  have p4:poch (x+t) (n+1)≠0:=(positive (by positivity) _).ne'
  have p5:poch (x+n-t) t≠0:=(positive xn _).ne'
  have p6:poch (x+n+1) t≠0:=(positive (by positivity) _).ne'
  have S:(-1:ℚ)^n=1:=by unfold n;rw [pow_mul];norm_num
  change answer (x+1/2) (x+t) n=weight (x+1/2) n*ratio x t n
  unfold answer weight ratio
  rw [S,show 2*(x+1/2)-1=2*x by ring,duplicate,
    show 2*x-(x+t)=x-t by ring,show x+1/2+1/2=x+1 by ring]
  have H:poch (x-t) n/poch x n=poch (x-t) t/poch (x+n-t) t:=by
    apply (div_eq_div_iff p1 p5).mpr
    exact shifted h n
  have G:poch (x+1) n/poch (x+t) (n+1)=poch x t/(x*poch (x+n+1) t):=by
    apply (div_eq_div_iff p4 (mul_ne_zero x0.ne' p6)).mpr
    convert high_shift x t n using 1 <;> ring
  calc
    _=(poch (x+1/2) n/((4:ℚ)^n*poch (x+1) n))*
       (poch (x-t) n/poch x n)*(poch (x+1) n/poch (x+t) (n+1)):=by
      field_simp [p1,p2,p3,p4] <;> ring
    _=_:=by rw [H,G];ring

def reduced (p:ℚ) (q l:ℕ):ℚ:=
  ∑k∈range (q+1),residue₀ p q k*ratio (B₀ p+q) (q-k) (2*l)

theorem physical {p:ℚ} (hp:1<p) (q l:ℕ):
    exactSource p q l=weight (a₀ p+q) (2*l)*reduced p q l:=by
  unfold exactSource reduced
  rw [mul_sum]
  apply sum_congr rfl;intro k hk
  have K:k≤q:=by have:=mem_range.mp hk;omega
  have X:((q-k:ℕ):ℚ)<B₀ p+q:=by rw [Nat.cast_sub K];unfold B₀;linarith [Nat.cast_nonneg (α:=ℚ) k]
  have C:B₀ p+q+(q-k:ℕ)=B₀ p+2*q-k:=by rw [Nat.cast_sub K];ring
  have A:B₀ p+q+1/2=a₀ p+q:=by unfold a₀ B₀;ring
  have H:=pole X l
  rw [A,C] at H
  rw [H];ring

#print axioms physical
end
end AdS4CFT3.MellinOddKKSpinFactoredSource
