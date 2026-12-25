import AdS4CFT3.D4FluxRankTwoFirstCrossPurity

/-! # Exhaustive first exchange of positive and negative monopole lines

For two matched magnetic charges s+h>0>s, calibration with both
signed color differences yields an explicit sum of nonnegative
integer penalties. The threshold has exactly one physical flow:
one ordered vector at each gauge node, no off-diagonal matter,
and the removal of one scalar at the positive line and one
antiscalar at the negative line. This excludes opposite-sign
fermionic or scalar competitors before applying the Haar integral. -/
namespace AdS4CFT3.D4FluxOppositePairPurity
open D4FluxRankTwoGroundTransport (RootTerms Matter physical balanced lf rf bit netL netR bare roots2 matter2 bit_nonneg)
open D4FluxFullIndexGroundGap (total2 difference join)
open D4FluxRankTwoFirstCrossPurity (roots crossings crosses_even)
def off (A B:Matter):ℤ:=A.b+A.c+B.b+B.c
def waste (R:RootTerms) (A B:Matter) (f l:ℕ):ℤ:=off A B+bit R.lm+bit R.rp+B.a+A.f+f+2*l
def chosen:RootTerms:=⟨true,false,false,true⟩
def forward (P:ℤ):Matter:=⟨P-1,0,0,0⟩
def backward (Q:ℤ):Matter:=⟨0,0,0,Q-1⟩
theorem calibrated {k s h:ℤ} {R:RootTerms} {A B:Matter} (H:0≤h) (g:balanced k s 0 h R (difference A B))
    (f l:ℕ):total2 s 0 h R A B f l=k*h+(2*h-1)*crossings R A B+2*waste R A B f l := by
  obtain ⟨L,M,T,U⟩:=g
  simp [difference,lf,rf] at L M T U
  unfold total2;rw [bare (d:=0) (by omega) H]
  simp [matter2,lf,rf,join,roots2,crossings,roots,waste,off,abs_of_nonneg H,abs_of_nonpos (neg_nonpos.mpr H)] at ⊢
  simp only [netL,netR] at L M T U
  linear_combination (norm:=ring_nf) (L-U)
theorem at_least {k s h:ℤ} (H:1≤h) {R:RootTerms} {A B:Matter} (P:physical A) (Q:physical B)
    (G:balanced k s 0 h R (difference A B)) (f l:ℕ) (cross:0<crossings R A B):
    k*h+2*(2*h-1)≤total2 s 0 h R A B f l := by
  have even:=crosses_even G;have C:2≤crossings R A B:=by omega
  rw [calibrated (by omega) G]
  have W:0≤waste R A B f l:=by
    rcases P with ⟨a,b,c,d⟩;rcases Q with ⟨e,t,y,z⟩
    unfold waste off;have j:=bit_nonneg R.lm;have q:=bit_nonneg R.rp;omega
  nlinarith [mul_nonneg (show 0≤2*h-1 by omega) (sub_nonneg.mpr C)]
theorem exact_flow {k s h:ℤ} (H:1≤h) {R:RootTerms} {A B:Matter} (P:physical A) (Q:physical B)
    (G:balanced k s 0 h R (difference A B)) (f l:ℕ) (cross:0<crossings R A B)
    (E:total2 s 0 h R A B f l=k*h+2*(2*h-1)):
    R=chosen ∧ A=forward (k*(s+h)) ∧ B=backward (-k*s) ∧ f=0 ∧ l=0 := by
  have even:=crosses_even G;have C:2≤crossings R A B:=by omega
  rw [calibrated (by omega) G] at E
  obtain ⟨a,b,c,d⟩:=P;obtain ⟨e,t,y,z⟩:=Q
  have J:=bit_nonneg R.lm;have K:=bit_nonneg R.rp
  have W:0≤waste R A B f l:=by unfold waste off;omega
  have F:0≤(2*h-1)*(crossings R A B-2):=mul_nonneg (by omega) (by omega)
  have eq:(2*h-1)*(crossings R A B-2)+2*waste R A B f l=0:=by linear_combination E
  have L:waste R A B f l=0:=by omega
  have V:crossings R A B=2:=by
    have V:(2*h-1)*(crossings R A B-2)=0:=by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp V).resolve_left (by omega))
  unfold waste off at L
  have A0:A.b=0 ∧ A.c=0 ∧ A.f=0:=by omega
  have B0:B.a=0 ∧ B.b=0 ∧ B.c=0:=by omega
  have X:roots R=2:=by unfold crossings at V;omega
  have R0:R=chosen:=by
    have bad:bit R.lm=0 ∧ bit R.rp=0:=by omega
    rcases R with ⟨i,j,u,v⟩;cases i <;>cases j <;>cases u <;>cases v <;>
      simp_all [roots,bit,chosen]
  subst R
  obtain ⟨ga,gb,gc,gd⟩:=G
  simp [difference,lf,rf,chosen,netL,netR,bit,A0.1,A0.2.1,A0.2.2,B0.1,B0.2.1,B0.2.2] at ga gb gc gd
  have Aeq:A.a=k*(s+h)-1:=by omega
  have Beq:B.f=-k*s-1:=by linear_combination -gb
  exact ⟨rfl,by cases A;unfold forward;simp_all [Matter.mk.injEq],by cases B;unfold backward;simp_all [Matter.mk.injEq],by omega,by omega⟩
theorem exists_flow (k s h:ℤ) (H:1≤h) (P:1≤k*(s+h)) (Q:1≤-k*s):
    let A:=forward (k*(s+h));let B:=backward (-k*s)
    physical A ∧ physical B ∧ balanced k s 0 h chosen (difference A B) ∧ crossings chosen A B=2 ∧
      total2 s 0 h chosen A B 0 0=k*h+2*(2*h-1) := by
  dsimp only
  have G:balanced k s 0 h chosen (difference (forward (k*(s+h))) (backward (-k*s))):=by
    simp [balanced,lf,rf,chosen,netL,netR,bit,difference,forward,backward] <;>ring_nf <;>simp
  have F:physical (forward (k*(s+h))):=⟨by change 0≤k*(s+h)-1;omega,le_rfl,le_rfl,le_rfl⟩
  have B:physical (backward (-k*s)):=⟨le_rfl,le_rfl,le_rfl,by change 0≤ -k*s-1;omega⟩
  exact ⟨F,B,G,by norm_num [crossings,roots,chosen,bit,forward,backward],by rw [calibrated (by omega) G];simp [crossings,roots,chosen,bit,waste,off,forward,backward];ring⟩
end AdS4CFT3.D4FluxOppositePairPurity
#print axioms AdS4CFT3.D4FluxOppositePairPurity.exact_flow
