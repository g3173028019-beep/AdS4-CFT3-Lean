import AdS4CFT3.D4FluxBareCasimirCuts

/-! # Exact color-flow minimization in an unequal U(2)×U(2) monopole sector

For the ground-letter reduction of the ABJM superconformal index
(arXiv:1007.4560, eqs. (2.2)–(2.12)), parameterize the ordered positive
fluxes as (s+2d+h,s) and (s+d+h,s+d). Thus d>0 is the separation of
the two spectra and h>0 the right internal splitting. Keep *all four*
signed adjoint numerator choices together with all nonnegative scalar
flows, rather than minimizing the scalar denominator alone. Twice the
index exponent is integral. The proof identifies the two, and only two,
root monomials that can survive at its minimum. -/
namespace AdS4CFT3.D4FluxRankTwoGroundTransport
open D4FluxBareCasimirCuts
def lf (s d h:ℤ):Flux 2:=![s+2*d+h,s]
def rf (s d h:ℤ):Flux 2:=![s+d+h,s+d]
structure Matter where
  a:ℤ
  b:ℤ
  c:ℤ
  f:ℤ
  deriving DecidableEq
structure RootTerms where
  lp:Bool
  lm:Bool
  rp:Bool
  rm:Bool
  deriving DecidableEq
def bit (z:Bool):ℤ:=if z then 1 else 0
theorem bit_nonneg (z:Bool):0≤bit z := by cases z <;>decide
theorem bit_eq (z:Bool):bit z=0 ↔ z=false := by cases z <;>decide
def netL (r:RootTerms):ℤ:=bit r.lp-bit r.lm
def netR (r:RootTerms):ℤ:=bit r.rp-bit r.rm
def physical (t:Matter):Prop:=0≤t.a ∧ 0≤t.b ∧ 0≤t.c ∧ 0≤t.f
/-- Vanishing of the four holonomy Fourier charges in the localized integrand. -/
def balanced (k s d h:ℤ) (r:RootTerms) (t:Matter):Prop:=
  t.a+t.b=k*(lf s d h 0)-netL r ∧ t.c+t.f=k*(lf s d h 1)+netL r ∧
  t.a+t.c=k*(rf s d h 0)+netR r ∧ t.b+t.f=k*(rf s d h 1)-netR r
def solution (k s d h:ℤ) (r:RootTerms) (x:ℤ):Matter:=
  ⟨k*(s+d+h)+netR r-x,k*d-netL r-netR r+x,x,k*s+netL r-x⟩
theorem all_flows (k s d h:ℤ) (r:RootTerms) (t:Matter):
    balanced k s d h r t ↔ t=solution k s d h r t.c := by
  cases t with | mk a b c f =>
    simp only [balanced,lf,rf,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,solution,
      Matter.mk.injEq,true_and,and_true]
    constructor
    · rintro ⟨A,B,C,D⟩;ring_nf at *;omega
    · rintro ⟨A,B,D⟩;ring_nf at *;omega
theorem bare {s d h:ℤ} (d0:0≤d) (h0:0≤h):epsilon (lf s d h) (rf s d h)=2*d := by
  have R (a:Flux 2):roots a=|a 0-a 1|:=by
    simp [roots,Fin.sum_univ_two,show (0:Fin 2)<1 by decide,show ¬(1:Fin 2)<0 by decide]
  rw [epsilon,R,R]
  simp only [pair,lf,rf,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  simp (disch:=omega) only [abs_of_nonneg,abs_of_nonpos];omega
def matter2 (s d h:ℤ) (t:Matter):ℤ:=
  let A:=lf s d h;let B:=rf s d h
  (1+2*|A 0-B 0|)*t.a+(1+2*|A 0-B 1|)*t.b+
  (1+2*|A 1-B 0|)*t.c+(1+2*|A 1-B 1|)*t.f
def roots2 (s d h:ℤ) (r:RootTerms):ℤ:=
  2*|lf s d h 0-lf s d h 1| * (bit r.lp+bit r.lm)+
  2*|rf s d h 0-rf s d h 1| * (bit r.rp+bit r.rm)
def grade2 (s d h:ℤ) (r:RootTerms) (t:Matter):ℤ:=
  2*epsilon (lf s d h) (rf s d h)+matter2 s d h t+roots2 s d h r
def ground2 (k s d h:ℤ):ℤ:=4*d+k*(2*s+2*d+h)+4*k*d*(s+d+h)
def excess (d h:ℤ) (r:RootTerms) (x:ℤ):ℤ:=d*bit r.lp+(d+h)*bit r.lm+h*bit r.rm+h*x
theorem exact_grade {k s d h:ℤ} (d0:0≤d) (h0:0≤h) {r:RootTerms} {t:Matter}
    (bal:balanced k s d h r t):
    grade2 s d h r t=ground2 k s d h+4*excess d h r t.c := by
  have E:=(all_flows k s d h r t).1 bal
  rw [grade2,bare d0 h0]
  nth_rw 1 [E]
  simp only [matter2,roots2,lf,rf,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,solution]
  simp (disch:=omega) only [abs_of_nonneg,abs_of_nonpos]
  unfold excess ground2 netL netR;ring
theorem ground_iff {k s d h:ℤ} (d0:0<d) (h0:0<h) {r:RootTerms} {t:Matter}
    (bal:balanced k s d h r t) (p:physical t):
    (ground2 k s d h≤grade2 s d h r t) ∧
    (grade2 s d h r t=ground2 k s d h ↔ t.c=0 ∧ r.lp=false ∧ r.lm=false ∧ r.rm=false) := by
  rw [exact_grade d0.le h0.le bal];unfold excess
  have u:=mul_nonneg d0.le (bit_nonneg r.lp)
  have v:=mul_nonneg (add_nonneg d0.le h0.le) (bit_nonneg r.lm)
  have w:=mul_nonneg h0.le (bit_nonneg r.rm)
  have x:=mul_nonneg h0.le p.2.2.1
  constructor
  · omega
  · constructor
    · intro eq
      have a:d*bit r.lp=0:=by omega
      have b:(d+h)*bit r.lm=0:=by omega
      have c:h*bit r.rm=0:=by omega
      have f:h*t.c=0:=by omega
      exact ⟨(mul_eq_zero.mp f).resolve_left h0.ne', (bit_eq _).mp ((mul_eq_zero.mp a).resolve_left d0.ne'),
        (bit_eq _).mp ((mul_eq_zero.mp b).resolve_left (add_pos d0 h0).ne'),
        (bit_eq _).mp ((mul_eq_zero.mp c).resolve_left h0.ne')⟩
    · rintro ⟨t0,a,b,c⟩;simp [t0,a,b,c,bit]
def surviving (u:Bool):RootTerms:=⟨false,false,u,false⟩
def leading (k s d h:ℤ) (u:Bool):Matter:=⟨k*(s+d+h)+bit u,k*d-bit u,0,k*s⟩
theorem two_candidates {k s d h:ℤ} (hu:0<d) (hv:0<h) {r:RootTerms} {t:Matter}
    (bal:balanced k s d h r t) (p:physical t):
    grade2 s d h r t=ground2 k s d h ↔ ∃u,r=surviving u ∧ t=leading k s d h u := by
  rw [(ground_iff hu hv bal p).2]
  constructor
  · rintro ⟨zero,A,B,C⟩
    have g: r=surviving r.rp:=by cases r;simpa [surviving] using And.intro A (And.intro B C)
    refine ⟨r.rp,g,?_⟩
    calc t=solution k s d h r t.c:=(all_flows k s d h r t).1 bal
         _=_:=by simp [solution,leading,netL,netR,zero,A,B,C,bit]
  · rintro ⟨u,rfl,rfl⟩;simp [surviving,leading]
theorem attained {k s d h:ℤ} (hk:0<k) (s0:0≤s) (d0:0<d) (h0:0<h) (u:Bool):
    physical (leading k s d h u) ∧ balanced k s d h (surviving u) (leading k s d h u) ∧
    grade2 s d h (surviving u) (leading k s d h u)=ground2 k s d h := by
  have a:=mul_nonneg hk.le (show 0≤s+d+h by omega)
  have b:=mul_pos hk d0
  have c:=mul_nonneg hk.le s0
  have p:physical (leading k s d h u):=by cases u <;>simp [leading,physical,bit] <;>omega
  have bal:balanced k s d h (surviving u) (leading k s d h u):=by
    rw [all_flows];cases u <;>simp [solution,leading,surviving,netL,netR,bit]
  exact ⟨p,bal,(two_candidates d0 h0 bal p).2 ⟨u,rfl,rfl⟩⟩
end AdS4CFT3.D4FluxRankTwoGroundTransport
#print axioms AdS4CFT3.D4FluxRankTwoGroundTransport.two_candidates
#print axioms AdS4CFT3.D4FluxRankTwoGroundTransport.attained
