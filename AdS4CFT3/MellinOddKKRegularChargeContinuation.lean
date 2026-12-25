import AdS4CFT3.MellinOddKKLeadingBarnesSource
import Mathlib.Algebra.Polynomial.Roots
/-!
# Recovering the regular charge ray from the physical odd KK tower

Some contour results naturally have an integer KK charge b and a
charge-dependent product length. An identity in all those physical
charges does extend to the continuous rational charge parameter when
*both* sides separately admit fixed-spin rational continuations with
no denominator zeros. The size of a charge-dependent product is not
itself a rationality proof. This criterion will be applied to the
actual threshold source, its angular projector and the fixed-spin
Pochhammer form of the independently normalized answer.
-/
namespace AdS4CFT3.MellinOddKKRegularChargeContinuation
open Polynomial Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKCompositionQuadrature (poch)

def Good (f:ℚ→ℚ):Prop:=∃N D:ℚ[X],∀p,1<p→0<D.eval p ∧ f p=N.eval p/D.eval p

theorem c (a:ℚ):Good (fun _=>a):=⟨C a,1,by simp⟩
theorem ident:Good (fun p=>p):=⟨X,1,by simp⟩
theorem add {f g:ℚ→ℚ} (F:Good f) (G:Good g):Good (fun p=>f p+g p):=by
  obtain ⟨a,b,B⟩:=F;obtain ⟨d,e,E⟩:=G
  refine ⟨a*e+d*b,b*e,?_⟩
  intro p hp;obtain ⟨x,h⟩:=B p hp;obtain ⟨y,j⟩:=E p hp
  simp only [eval_add,eval_mul,h,j]
  exact ⟨mul_pos x y,by field_simp⟩
theorem mul {f g:ℚ→ℚ} (F:Good f) (G:Good g):Good (fun p=>f p*g p):=by
  obtain ⟨a,b,B⟩:=F;obtain ⟨d,e,E⟩:=G
  refine ⟨a*d,b*e,?_⟩
  intro p hp;obtain ⟨x,h⟩:=B p hp;obtain ⟨y,j⟩:=E p hp
  simp only [eval_mul,h,j];exact ⟨mul_pos x y,by ring⟩
theorem div {f g:ℚ→ℚ} (F:Good f) (G:Good g) (reg:∀p,1<p→0<g p):Good (fun p=>f p/g p):=by
  obtain ⟨a,b,B⟩:=F;obtain ⟨d,e,E⟩:=G
  refine ⟨a*e,b*d,?_⟩
  intro p hp;obtain ⟨x,h⟩:=B p hp;obtain ⟨y,j⟩:=E p hp
  have v:0<d.eval p:=by have:=reg p hp;rw [j] at this;exact (div_pos_iff_of_pos_right y).mp this
  simp only [eval_mul,h,j]
  exact ⟨mul_pos x v,by field_simp⟩
theorem subst {f g:ℚ→ℚ} (F:Good f) (eq:∀p,f p=g p):Good g:=by rw [←funext eq];exact F

theorem pow {f:ℚ→ℚ} (F:Good f) (n:ℕ):Good (fun p=>f p^n):=by
  induction n with
  | zero=>simpa using c 1
  | succ n ih=>simpa only [pow_succ] using mul ih F
theorem rising {f:ℚ→ℚ} (F:Good f) (n:ℕ):Good (fun p=>poch (f p) n):=by
  induction n with
  | zero=>exact c 1
  | succ n ih=>exact mul (add F (c n)) ih
theorem rising_pos (n:ℕ) {a:ℚ} (ha:0<a):0<poch a n:=by
  induction n with
  | zero=>norm_num [poch]
  | succ n ih=>change 0<(a+n)*poch a n;positivity
theorem finite (f:ℕ→ℚ→ℚ) (F:∀i,Good (f i)) (n:ℕ):Good (fun p=>∑i∈range n,f i p):=by
  induction n with
  | zero=>simpa using c 0
  | succ n ih=>simpa only [sum_range_succ] using add ih (F n)

theorem odd_regular (b:ℕ):1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
theorem distinct:Function.Injective oddCharge:=by
  intro b d h;unfold oddCharge at h
  exact_mod_cast (show (b:ℚ)=(d:ℚ) by linarith)
theorem all_regular {f g:ℚ→ℚ} (F:Good f) (G:Good g) (data:∀b,f (oddCharge b)=g (oddCharge b))
    {p:ℚ} (hp:1<p):f p=g p:=by
  obtain ⟨a,b,B⟩:=F;obtain ⟨d,e,E⟩:=G
  let P:=a*e-d*b
  have Z:P=0:=by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective distinct).mono
    rintro _ ⟨k,rfl⟩
    obtain ⟨s,v⟩:=B _ (odd_regular k);obtain ⟨t,w⟩:=E _ (odd_regular k)
    have K:=data k;rw [v,w] at K
    change P.eval (oddCharge k)=0
    simpa only [P,eval_sub,eval_mul,sub_eq_zero] using (div_eq_div_iff s.ne' t.ne').mp K
  have V:=congrArg (fun z:ℚ[X]=>z.eval p) Z
  obtain ⟨s,v⟩:=B _ hp;obtain ⟨t,w⟩:=E _ hp
  rw [v,w];apply (div_eq_div_iff s.ne' t.ne').2
  simpa only [P,eval_sub,eval_mul,eval_zero,sub_eq_zero] using V
#print axioms all_regular
end AdS4CFT3.MellinOddKKRegularChargeContinuation
