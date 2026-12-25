import AdS4CFT3.D4FluxCoincidentGroundFlows

/-! # No omitted bifundamental letter contaminates the ABJM ground coefficient

The *full* matter single-letter index of arXiv:0903.4172 has both
orientations, bosons of grade |m−m̃|+1/2, fermions one unit above
them, and derivative descendants in steps of two. A backward letter
can alter the optimal color route, so simply declaring all omitted
letters heavier is insufficient. We keep the signed color table,
pay the true unsigned costs, and prove an exact positive residual
after using the four Gauss constraints and the vector root numerators.
This justifies the reduced-letter ground calculation in this rank-two
flux chamber even though the individual monopole connections differ. -/
namespace AdS4CFT3.D4FluxFullIndexGroundGap
open D4FluxRankTwoGroundTransport
open D4FluxCoincidentGroundFlows (allowedRoot flow)
def zero:Matter:=⟨0,0,0,0⟩
def join (A B:Matter):Matter:=⟨A.a+B.a,A.b+B.b,A.c+B.c,A.f+B.f⟩
def difference (A B:Matter):Matter:=⟨A.a-B.a,A.b-B.b,A.c-B.c,A.f-B.f⟩
def total2 (s d h:ℤ) (r:RootTerms) (forward backward:Matter) (fermions derivatives:ℕ):ℤ:=
  2*D4FluxBareCasimirCuts.epsilon (lf s d h) (rf s d h)+roots2 s d h r+
      matter2 s d h (join forward backward)+2*fermions+4*derivatives
def reversePenalty (d h:ℤ) (B:Matter):ℤ:=
  (2+4*d)*(B.a+B.c+B.f)+(2+4*(d+h))*B.b
theorem cost_compare (s d h:ℤ) (r:RootTerms) (A B:Matter) (N L:ℕ):
    total2 s d h r A B N L=grade2 s d h r (difference A B)+2*matter2 s d h B+2*N+4*L := by
  unfold total2 grade2 matter2 join difference;ring
theorem penalty {s d h:ℤ} (D:0≤d) (H:0≤h) (B:Matter):
    2*matter2 s d h B-4*h*B.c=reversePenalty d h B := by
  simp only [matter2,lf,rf,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  simp (disch:=omega) only [abs_of_nonneg,abs_of_nonpos];unfold reversePenalty;ring
theorem residual {k s d h:ℤ} (D:0≤d) (H:0≤h) {r:RootTerms} {A B:Matter}
    (bal:balanced k s d h r (difference A B)) (F L:ℕ):
    total2 s d h r A B F L=ground2 k s d h+4*excess d h r A.c+reversePenalty d h B+2*F+4*L := by
  rw [cost_compare,exact_grade D H bal,←penalty D H]
  unfold excess difference;ring
theorem reverse_gap {d h:ℤ} (D:0≤d) (H:0≤h) {B:Matter} (P:physical B):
    2*(B.a+B.b+B.c+B.f)≤reversePenalty d h B := by
  obtain ⟨a,b,c,f⟩:=P
  unfold reversePenalty
  nlinarith [mul_nonneg D (add_nonneg a (add_nonneg c f)),mul_nonneg (add_nonneg D H) b]
theorem exact_zero {d h:ℤ} (D:0≤d) (H:0≤h) {B:Matter} (P:physical B):
    reversePenalty d h B=0 ↔ B=zero := by
  constructor
  · intro e
    have bound:=reverse_gap D H P
    obtain ⟨a,b,c,f⟩:=P
    cases B;unfold zero at *;simp_all only [Matter.mk.injEq];omega
  · rintro rfl;simp [reversePenalty,zero]
theorem lower {k s d h:ℤ} (D:0≤d) (H:0≤h) {r:RootTerms} {A B:Matter}
    (bal:balanced k s d h r (difference A B)) (P:physical A) (Q:physical B) (F L:ℕ):
    ground2 k s d h+2*(B.a+B.b+B.c+B.f)+2*F+4*L≤total2 s d h r A B F L := by
  rw [residual D H bal]
  have a:=mul_nonneg D (bit_nonneg r.lp)
  have b:=mul_nonneg (add_nonneg D H) (bit_nonneg r.lm)
  have c:=mul_nonneg H (bit_nonneg r.rm)
  have f:=mul_nonneg H P.2.2.1
  have v:=reverse_gap D H Q;unfold excess;omega
theorem ground_only {k s d h:ℤ} (D:0≤d) (H:0≤h) {r:RootTerms} {A B:Matter}
    (bal:balanced k s d h r (difference A B)) (P:physical A) (Q:physical B) (F L:ℕ):
    total2 s d h r A B F L=ground2 k s d h ↔
    B=zero ∧ F=0 ∧ L=0 ∧ grade2 s d h r A=ground2 k s d h := by
  constructor
  · intro eq
    have z:=lower D H bal P Q F L
    obtain ⟨a,b,c,f⟩:=Q
    have B0:B=zero:=by cases B;unfold zero;simp_all only [Matter.mk.injEq];omega
    have F0:F=0:=by omega
    have L0:L=0:=by omega
    refine ⟨B0,F0,L0,?_⟩
    simpa [B0,F0,L0,cost_compare,difference,zero,matter2] using eq
  · rintro ⟨rfl,rfl,rfl,e⟩;simpa [cost_compare,difference,zero,matter2] using e
theorem split {k s d h:ℤ} (D:0<d) (H:0<h) {r:RootTerms} {A B:Matter}
    (bal:balanced k s d h r (difference A B)) (P:physical A) (Q:physical B) (F L:ℕ):
    total2 s d h r A B F L=ground2 k s d h ↔ B=zero ∧ F=0 ∧ L=0 ∧
      ∃u,r=surviving u ∧ A=leading k s d h u := by
  rw [ground_only D.le H.le bal P Q];by_cases b:B=zero
  · subst B;simp [difference,zero] at bal;rw [two_candidates D H bal P]
  · simp [b]
theorem enhanced {k s d:ℤ} (D:0<d) {r:RootTerms} {A B:Matter}
    (bal:balanced k s d 0 r (difference A B)) (P:physical A) (Q:physical B) (F L:ℕ):
    total2 s d 0 r A B F L=ground2 k s d 0 ↔ B=zero ∧ F=0 ∧ L=0 ∧
      ∃p m x,0≤x ∧ x≤k*s ∧ r=allowedRoot p m ∧ A=flow k s d x p m := by
  rw [ground_only D.le le_rfl bal P Q];by_cases b:B=zero
  · subst B;simp [difference,zero] at bal;rw [D4FluxCoincidentGroundFlows.minimal D bal P]
  · simp [b]
end AdS4CFT3.D4FluxFullIndexGroundGap
#print axioms AdS4CFT3.D4FluxFullIndexGroundGap.split
#print axioms AdS4CFT3.D4FluxFullIndexGroundGap.enhanced
