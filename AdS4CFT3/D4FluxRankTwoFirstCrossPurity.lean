import AdS4CFT3.D4FluxFullIndexGroundGap
import AdS4CFT3.D4FluxRankTwoHolonomyIntegrand

/-! # First flux-changing terms in the actual paired rank-two index

For the two positive-or-zero magnetic values s+h,s, h>0, the two
node Gauss conditions force an even number of elements crossing
the magnetic cut. At the onset x^{2h} above the ground there are
exactly two, all scalar quanta run forward, and no fermion or
derivative is present. This precise statement includes the four
ordered root choices in the localized numerator and will permit
summing their *signs*, beyond just finding earliest Fock support. -/
namespace AdS4CFT3.D4FluxRankTwoFirstCrossPurity
open D4FluxRankTwoGroundTransport
open D4FluxFullIndexGroundGap (total2 zero join difference)
def count (A:Matter):ℤ:=A.a+A.b+A.c+A.f
def roots (r:RootTerms):ℤ:=bit r.lp+bit r.lm+bit r.rp+bit r.rm
def crossings (r:RootTerms) (A B:Matter):ℤ:=roots r+A.b+A.c+B.b+B.c
theorem trace_gauss {k s h:ℤ} {r:RootTerms} {A B:Matter} (g:balanced k s 0 h r (difference A B)):
    count A-count B=k*(2*s+h) ∧ netL r+netR r+A.b-A.c-B.b+B.c=0 := by
  rcases g with ⟨a,b,c,d⟩
  simp [difference,lf,rf] at a b c d
  unfold count;constructor <;>linear_combination (norm:=ring_nf) (a+b) <;>try linarith
theorem crosses_even {k s h:ℤ} {r:RootTerms} {A B:Matter} (g:balanced k s 0 h r (difference A B)):
    2∣crossings r A B := by
  have e:=(trace_gauss g).2
  refine ⟨bit r.lm+bit r.rm+A.c+B.b,?_⟩
  unfold crossings roots netL netR at *;linear_combination e
theorem frequency {k s h:ℤ} {r:RootTerms} {A B:Matter} (hh:0≤h) (g:balanced k s 0 h r (difference A B)) (f l:ℕ):
    total2 s 0 h r A B f l=k*(2*s+h)+2*h*crossings r A B+2*count B+2*f+4*l := by
  have b:=bare (s:=s) (d:=0) (h:=h) (by omega) hh
  have E:=(trace_gauss g).1
  unfold total2;rw [b]
  simp [roots2,matter2,lf,rf,join,count,crossings,roots,abs_of_nonneg hh,abs_of_nonpos (neg_nonpos.mpr hh)] at E ⊢
  linear_combination E
theorem onset {k s h:ℤ} {r:RootTerms} {A B:Matter} (hh:0<h) (g:balanced k s 0 h r (difference A B))
    (P:physical B) (f l:ℕ) (eng:total2 s 0 h r A B f l=k*(2*s+h)+4*h) (cross:0<crossings r A B):
    crossings r A B=2 ∧ B=zero ∧ f=0 ∧ l=0 := by
  rw [frequency hh.le g] at eng
  have z:=crosses_even g;have low:2≤crossings r A B:=by omega
  rcases P with ⟨a,b,c,d⟩
  have n:0≤count B:=by unfold count;omega
  have L:0≤h*(crossings r A B-2):=mul_nonneg hh.le (sub_nonneg.mpr low)
  have C:count B=0:=by nlinarith [show 0≤(f:ℤ) by positivity,show 0≤(l:ℤ) by positivity]
  have aux:2*(f:ℤ)+4*(l:ℤ)+2*(h*(crossings r A B-2))=0:=by linear_combination eng-2*C
  have J:(f:ℤ)=0 ∧ (l:ℤ)=0 ∧ h*(crossings r A B-2)=0:=by omega
  have X:=sub_eq_zero.mp ((mul_eq_zero.mp J.2.2).resolve_left hh.ne')
  refine ⟨X,?_,by exact_mod_cast J.1,by exact_mod_cast J.2.1⟩
  cases B;unfold count at C;unfold zero;simp_all [Matter.mk.injEq] <;>omega
end AdS4CFT3.D4FluxRankTwoFirstCrossPurity
#print axioms AdS4CFT3.D4FluxRankTwoFirstCrossPurity.onset
