import AdS4CFT3.MellinOddKKRationalNewtonSource
import AdS4CFT3.MellinOddKKCollinearProjectedParity
/-!
# The actual incoming radial Ward source has a closed angular projector

At all radial q the original incoming Taylor series is a sum of
simple denominators with common hypergeometric prefactors. Applying
the signed collinear inverse to one summand and its exact Newton
pole formula leaves one Pochhammer ratio. Crossing contributes only
the known even-spin projection. Thus the projected source has q+1
terms independent of spin, with no angular coefficient sampling.
-/
namespace AdS4CFT3.MellinOddKKClosedSourceProjection
open Finset
open MellinOddKKClosedCollinearInverse (dual)
open MellinOddKKClosedCollinearProjection (project finite_sum linear)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ residue₀ U₀ source₀)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKBarnesCrossedMoment (signed)
open MellinOddKKLeadingBarnesSource (reflect)
noncomputable section

def incoming (A c:ℚ) (m:ℕ):ℚ:=poch A m^2/((m.factorial:ℚ)*poch (2*A-1) m*(c+m))
def answer (A c:ℚ) (n:ℕ):ℚ:=
    (-1:ℚ)^n*poch A n^2*poch (2*A-1-c) n/(poch (2*A-1) (2*n)*poch c (n+1))

theorem term {A c:ℚ} (hA:1/2<A) (hc:0<c) (n i:ℕ) (I:i≤n):
    dual A i n*incoming A c i=
      ((-1:ℚ)^n*poch A n^2/((n.factorial:ℚ)*poch (2*A-1) (2*n)))*
        ((-1:ℚ)^i*(n.choose i:ℚ)*poch (2*A-1+i) n/(c+i)):=by
  let B:=2*A-1
  have B0:0<B:=by unfold B;linarith
  have A0:0<A:=by linarith
  have P:poch A n=poch A i*poch (A+i) (n-i):=by rw [←append,Nat.add_sub_of_le I]
  have Q:poch B (2*n)=poch B i*poch (B+i) n*poch (B+i+n) (n-i):=by
    rw [←append,←show B+((i+n:ℕ):ℚ)=B+i+n by push_cast;ring,←append,
      show i+n+(n-i)=2*n by omega]
  have C:((n.choose i:ℕ):ℚ)*(i.factorial:ℚ)*((n-i).factorial:ℚ)=n.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial I
  have F:(n.choose i:ℚ)=n.factorial/((i.factorial:ℚ)*((n-i).factorial:ℚ)):=
    (eq_div_iff (by positivity)).mpr (by linear_combination C)
  have S:(-1:ℚ)^(n-i)=(-1)^n*(-1)^i:=by
    rw [signed n i I];rw [←mul_assoc,←mul_pow];norm_num
  unfold dual incoming
  rw [ite_eq_left I,show 2*A+i+n-1=B+i+n by unfold B;ring]
  change _=(((-1:ℚ)^n*poch A n^2)/((n.factorial:ℚ)*poch B (2*n)))*
    ((-1:ℚ)^i*(n.choose i:ℚ)*poch (B+i) n/(c+i))
  rw [show 2*A-1=B by rfl,P,Q,F,S]
  have H₁:poch B i≠0:=(positive B0 _).ne'
  have H₂:poch (B+i) n≠0:=(positive (by positivity) _).ne'
  have H₃:poch (B+i+n) (n-i)≠0:=(positive (by positivity) _).ne'
  have H₄:c+(i:ℚ)≠0:=by positivity
  field_simp [H₁,H₂,H₃,H₄] <;> ring

theorem projected {A c:ℚ} (hA:1/2<A) (hc:0<c) (n:ℕ):
    project A (incoming A c) n=answer A c n:=by
  unfold project
  rw [sum_congr rfl (fun i hi=>term hA hc n i (by have:=mem_range.mp hi;omega)),←mul_sum,
    MellinOddKKRationalNewtonSource.original hc]
  unfold answer
  have E:poch (2*A-1) (2*n)≠0:=(positive (by linarith) _).ne'
  have F:poch c (n+1)≠0:=(positive hc _).ne'
  field_simp [E,F,show (n.factorial:ℚ)≠0 by positivity] <;> ring

theorem original_incoming {p:ℚ} (hp:1<p) (q n:ℕ):
    project (a₀ p+q) (U₀ p q) n=
      ∑k∈range (q+1),residue₀ p q k*answer (a₀ p+q) (B₀ p+2*q-k) n:=by
  unfold U₀
  rw [finite_sum]
  apply sum_congr rfl;intro k hk
  change project (a₀ p+q) (fun m=>residue₀ p q k*incoming (a₀ p+q) (B₀ p+2*q-k) m) n=_
  have H:k≤q:=by have:=mem_range.mp hk;omega
  rw [linear,projected]
  · unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) q]
  · unfold B₀;have E:(k:ℚ)≤q:=by exact_mod_cast H
    linarith [Nat.cast_nonneg (α:=ℚ) q]

theorem even_source {p:ℚ} (hp:1<p) (q l:ℕ):
    project (a₀ p+q) (source₀ p q) (2*l)=
      ∑k∈range (q+1),residue₀ p q k*answer (a₀ p+q) (B₀ p+2*q-k) (2*l):=by
  let A:=a₀ p+q
  have HA:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) q]
  have H:source₀ p q=fun n=>(reflect A (U₀ p q) n+U₀ p q n)/2:=by funext n;rfl
  have E:project A (source₀ p q) (2*l)=
      (project A (reflect A (U₀ p q)) (2*l)+project A (U₀ p q) (2*l))/2:=by
    rw [H];unfold project;rw [←sum_add_distrib,sum_div]
    apply sum_congr rfl;intro n hn;ring
  change project A (source₀ p q) (2*l)=_
  rw [E,MellinOddKKCollinearProjectedParity.eigen HA,pow_mul]
  norm_num
  exact original_incoming hp q (2*l)

#print axioms even_source
end
end AdS4CFT3.MellinOddKKClosedSourceProjection
