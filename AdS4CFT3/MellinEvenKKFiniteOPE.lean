import AdS4CFT3.MellinEvenKKElasticRecursion
import AdS4CFT3.MellinEvenKKWilsonSum
/-! # Finite *CFT* data determine the all-twist mixed D⁶R⁴ tower

The measured inputs may now be physical primary insertions rather than raw
Mellin moments. The conic lower-triangular matrix of true descendants has no
spin-zero to spin-two edge, an independent degree theorem. At fixed flat
symbol the first three spin-two and first five spin-zero weighted CFT data
suffice. This is an upper bound, not a claim of eight independently
realizable supervertices. -/
namespace AdS4CFT3.MellinEvenKKFiniteOPE
open Finset MellinEvenKKOPE MellinEvenKKPolyBarnes MellinEvenKKDescendantKinematics
open MellinEvenKKAllShell MellinEvenKKAllBarnes MellinD6MixedWard MellinEvenKKTomography
noncomputable section
def W (b n i:ℕ):ℂ:=(lead (b+n) (2*i):ℂ)
def S (b t n j J:ℕ):ℂ:=(sub (b+t) (b+n) j J:ℂ)
theorem nz (b n i:ℕ):W b n i≠0:=MellinEvenKKElasticRecursion.lead_ne _ _
theorem no_edge (b t n:ℕ):S b t n 0 2=0:=by
  rw [S,←sub_actual _ _ _ _ (by decide)]
  exact annihilate _ _ _ ((bound ..).trans_lt (by decide))
theorem row {b:ℕ}{A:ℕ→ℕ→ℂ}(E:Expansion b A)(w:E.w=phys)(zero:∀t i,1 < i→E.a t i=0)(n i:ℕ):
    A n i=W b n i*E.a n i+
      ∑t∈range n,(E.a t 0*S b t n 0 (2*i)+E.a t 1*S b t n 2 (2*i)):=by
  have h:=E.row n i
  have ww:(leadWeight (b+n) (2*i):ℂ)=W b n i:=by rw [W,←lead_real];norm_cast
  simp only [w,MellinEvenKKOPE.diag,ww] at h;rw [h];congr 1;apply sum_congr rfl;intro t ht
  rw [tsum_eq_sum (s:=range 2) (by intro l hl;rw [zero t l (by simpa using hl),zero_mul])]
  simp [sum_range_succ,sub_actual,S]
theorem upper {b:ℕ}{A:ℕ→ℕ→ℂ}(E:Expansion b A)(w:E.w=phys)(z:∀t i,1 < i→E.a t i=0)(n:ℕ):
    A n 1=W b n 1*E.a n 1+∑t∈range n,E.a t 1*S b t n 2 2:=by
  simpa only [Nat.mul_one,no_edge,mul_zero,zero_add] using row E w z n 1
/-- For fixed external KK charge this is precisely the nonzero external double pole. -/
def sign (b n:ℕ):ℂ:= -MellinEvenKKPole.weight b (b+n)/4
theorem sign_ne (b n:ℕ):sign b n≠0:=by
  apply div_ne_zero (neg_ne_zero.mpr ((MellinEvenKKPole.supported b (b+n)).mpr (by omega))) (by norm_num)
theorem measure₂ {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal k N)(C:Contact k M)(D:Contact k N)
    (g:F.g=G.g)(b:ℕ)(start:∀i,i<3→measuredAt k (b+i) 2 M=measuredAt k (b+i) 2 N)(n:ℕ):
    measuredAt k (b+n) 2 M=measuredAt k (b+n) 2 N:=by
  have e:rec₄ k (b+n) M=rec₄ k (b+n) N:=by
    apply MellinEvenKKWilsonSum.rigidity₃ (fun i=>rec₄ k (b+i) M) (fun i=>rec₄ k (b+i) N) _ _ n
    · intro i hi;unfold rec₄;rw [start i hi]
    · intro i
      have h:MellinEvenKKWilsonSum.D₃ (fun u=>rec₄ k u M) (b+i)=MellinEvenKKWilsonSum.D₃ (fun u=>rec₄ k u N) (b+i):=by
        rw [MellinEvenKKWilsonSum.third F C,MellinEvenKKWilsonSum.third G D,g]
      simpa only [MellinEvenKKWilsonSum.D₃,Nat.add_assoc] using h
  rw [(recover F C _).1,(recover G D _).1] at e;rw [(low F C _).2,(low G D _).2,e]
/-- Physical low-spin samples through external threshold+powers 0..2 and 0..4. -/
theorem spin_two_determined {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal k N)(C:Contact k M)(D:Contact k N)
    (g:F.g=G.g)(E:Expansion (k+1) (MellinEvenKKOPE.logAt k M))(Q:Expansion (k+1) (MellinEvenKKOPE.logAt k N))
    (we:E.w=phys)(wq:Q.w=phys)
    (j2:∀n,n<3→E.a n 1=Q.a n 1)(n:ℕ):E.a n 1=Q.a n 1:=by
  have ez:=mixed_cutoff F C E;have qz:=mixed_cutoff G D Q
  have e2:=upper E we ez;have q2:=upper Q wq qz
  have z₂ (n:ℕ)(hn:n<3):measuredAt k (k+1+n) 2 M=measuredAt k (k+1+n) 2 N:=by
    apply mul_left_cancel₀ (a:=sign (k+1) n) (sign_ne (k+1) n)
    change MellinEvenKKOPE.logAt k M n 1=MellinEvenKKOPE.logAt k N n 1
    rw [e2,q2,j2 n hn];congr 1;apply sum_congr rfl;intro t ht;rw [j2 t (by have :=mem_range.mp ht;omega)]
  have log₂ (n:ℕ):MellinEvenKKOPE.logAt k M n 1=MellinEvenKKOPE.logAt k N n 1:=by
    simp only [MellinEvenKKOPE.logAt,Nat.mul_one,measure₂ F G C D g (k+1) z₂ n]
  have a₂ (n:ℕ):E.a n 1=Q.a n 1:=by
    induction n using Nat.strong_induction_on with
    | ind n ih=>
      have H:=log₂ n;rw [e2,q2] at H
      have eq:(∑t∈range n,E.a t 1*S (k+1) t n 2 2)=∑t∈range n,Q.a t 1*S (k+1) t n 2 2:=
        sum_congr rfl (fun t ht=>by rw [ih t (mem_range.mp ht)])
      rw [eq] at H;exact mul_left_cancel₀ (nz _ _ _) (add_right_cancel H)
  exact a₂ n
theorem determined {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal k N)(C:Contact k M)(D:Contact k N)
    (g:F.g=G.g)(E:Expansion (k+1) (MellinEvenKKOPE.logAt k M))(Q:Expansion (k+1) (MellinEvenKKOPE.logAt k N))
    (we:E.w=phys)(wq:Q.w=phys)
    (j2:∀n,n<3→E.a n 1=Q.a n 1)(j0:∀n,n<5→E.a n 0=Q.a n 0)(n i:ℕ):
    E.a n i=Q.a n i:=by
  have ez:=mixed_cutoff F C E;have qz:=mixed_cutoff G D Q
  have e2:=upper E we ez;have q2:=upper Q wq qz
  have z₂ (n:ℕ)(hn:n<3):measuredAt k (k+1+n) 2 M=measuredAt k (k+1+n) 2 N:=by
    apply mul_left_cancel₀ (a:=sign (k+1) n) (sign_ne (k+1) n)
    change MellinEvenKKOPE.logAt k M n 1=MellinEvenKKOPE.logAt k N n 1
    rw [e2,q2,j2 n hn];congr 1;apply sum_congr rfl;intro t ht;rw [j2 t (by have :=mem_range.mp ht;omega)]
  have log₂ (n:ℕ):MellinEvenKKOPE.logAt k M n 1=MellinEvenKKOPE.logAt k N n 1:=by
    simp only [MellinEvenKKOPE.logAt,Nat.mul_one,measure₂ F G C D g (k+1) z₂ n]
  have a₂:=spin_two_determined F G C D g E Q we wq j2
  have er:=row E we ez;have qr:=row Q wq qz
  have z₀ (n:ℕ)(hn:n<5):measuredAt k (k+1+n) 0 M=measuredAt k (k+1+n) 0 N:=by
    apply mul_left_cancel₀ (a:=sign (k+1) n) (sign_ne (k+1) n)
    change MellinEvenKKOPE.logAt k M n 0=MellinEvenKKOPE.logAt k N n 0
    rw [er,qr,j0 n hn];congr 1;apply sum_congr rfl;intro t ht
    rw [a₂ t,j0 t (by have :=mem_range.mp ht;omega)]
  have a₀ (n:ℕ):E.a n 0=Q.a n 0:=by
    induction n using Nat.strong_induction_on with
    | ind n ih=>
      have zz: MellinEvenKKOPE.logAt k M n 0=MellinEvenKKOPE.logAt k N n 0:=by
        simp only [MellinEvenKKOPE.logAt,Nat.mul_zero,(MellinEvenKKWilsonSum.finite F G C D g (k+1) z₂ z₀ n).2]
      rw [er,qr] at zz
      have eq:(∑t∈range n,(E.a t 0*S (k+1) t n 0 (2*0)+E.a t 1*S (k+1) t n 2 (2*0)))=
        ∑t∈range n,(Q.a t 0*S (k+1) t n 0 (2*0)+Q.a t 1*S (k+1) t n 2 (2*0)):=
        sum_congr rfl (fun t ht=>by rw [a₂ t,ih t (mem_range.mp ht)])
      rw [eq] at zz;exact mul_left_cancel₀ (nz _ _ _) (add_right_cancel zz)
  rcases i with _|i
  · exact a₀ n
  rcases i with _|i
  · exact a₂ n
  rw [ez n _ (by omega),qz n _ (by omega)]
theorem bounded {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal k N)(C:Contact k M)(D:Contact k N)
    (g:F.g=G.g)(E:Expansion (k+1) (MellinEvenKKOPE.logAt k M))(Q:Expansion (k+1) (MellinEvenKKOPE.logAt k N))
    (we:E.w=phys)(wq:Q.w=phys)(n i:ℕ)
    (j2:∀t,t≤n→t<3→E.a t 1=Q.a t 1)(j0:∀t,t≤n→t<5→E.a t 0=Q.a t 0):
    E.a n i=Q.a n i:=by
  by_cases high:1 < i
  · rw [mixed_cutoff F C E n i high,mixed_cutoff G D Q n i high]
  by_cases is₂:i=1
  · subst i;by_cases low:n<3
    · exact j2 n le_rfl low
    · exact spin_two_determined F G C D g E Q we wq (fun t ht=>j2 t (by omega) ht) n
  have :i=0:=by omega
  subst i;by_cases low:n<5
  · exact j0 n le_rfl low
  · exact determined F G C D g E Q we wq (fun t ht=>j2 t (by omega) ht) (fun t ht=>j0 t (by omega) ht) n 0
#print axioms bounded
end
end AdS4CFT3.MellinEvenKKFiniteOPE
