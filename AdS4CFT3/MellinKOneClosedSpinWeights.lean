import AdS4CFT3.MellinOddKKHalfSpinProjection
/-!
# Product form of the spherical KK spin moments

For the physical half-integral probe the alternating spin projector
reduces to a product in (2n+1)². The only input to the rational part
is the classical contiguous relation of the shifted Legendre Mellin
sum, already proved in `MellinLegendre.recur`. Keeping this interface
separate avoids rebuilding all legacy AdS group-theory dependencies
for an algebraic manipulation. The named adapter supplies its actual
Mellin transform, rather than presuming any OPE values.
-/
namespace AdS4CFT3.MellinKOneClosedSpinWeights
open Finset

def gap (n m:ℕ):ℚ:=(2*(n:ℚ)+1)^2-(2*(m:ℚ))^2
def weight (n:ℕ):ℕ→ℚ
  | 0=>1/(3*(2*(n:ℚ)+1))
  | m+1=>weight n m*(2*(m:ℚ)+1)^2/gap n (m+1)

theorem gap_pos {n m:ℕ} (reg:m≤n):0<gap n m:=by
  have le:(m:ℚ)≤n:=by exact_mod_cast reg
  dsimp [gap]
  rw [sq_sub_sq]
  apply mul_pos <;> linarith [Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) m]

theorem weight_pos (n m:ℕ) (reg:m≤n):0<weight n m:=by
  induction m with
  | zero=>unfold weight;positivity
  | succ m ih=>rw [weight];exact div_pos (mul_pos (ih (by omega)) (by positivity)) (gap_pos reg)

structure MellinLaw (S:ℚ→ℕ→ℚ):Prop where
  initial : ∀c,0<c→S c 0=1/c
  step : ∀c,0<c→∀n:ℕ,(c+(n:ℚ)+1)*S c (n+1)=((n:ℚ)+1-c)*S c n

/-- Contiguity in the spectral argument, deduced from contiguity in
spin with no division by c−n: the coefficient is allowed to vanish. -/
theorem shift {S:ℚ→ℕ→ℚ} (L:MellinLaw S) {c:ℚ} (hc:0<c) (n:ℕ):
    (c-n)*(c+n+1)*S (c+1) n=c^2*S c n:=by
  induction n with
  | zero=>rw [L.initial c hc,L.initial _ (by positivity)];push_cast;field_simp [hc.ne',show c+1≠0 by positivity] <;> ring
  | succ n ih=>
    have R:=L.step c hc n
    have T:=L.step (c+1) (by positivity) n
    push_cast
    apply mul_left_cancel₀ (show c+n+1≠0 by positivity)
    linear_combination (c+(n:ℚ)+1)*(c-n-1)*T+((n:ℚ)+1-c)*ih-c^2*R

def halfRow (S:ℚ→ℕ→ℚ) (n m:ℕ):ℚ:=(-1)^m/6*S ((m:ℚ)+1/2) n

theorem radial {S:ℚ→ℕ→ℚ} (L:MellinLaw S) (n m:ℕ):
    gap n (m+1)*halfRow S n (m+1)=(2*(m:ℚ)+1)^2*halfRow S n m:=by
  have E:=shift L (c:=(m:ℚ)+1/2) (by positivity) n
  unfold gap halfRow
  push_cast
  rw [show (m:ℚ)+1+1/2=m+1/2+1 by ring,pow_succ]
  linear_combination (4/6:ℚ)*(-1:ℚ)^m*E

theorem base {S:ℚ→ℕ→ℚ} (L:MellinLaw S) (n:ℕ):S (1/2) n=2/(2*(n:ℚ)+1):=by
  induction n with
  | zero=>rw [L.initial _ (by norm_num)];norm_num
  | succ n ih=>
    have E:=L.step (1/2) (by norm_num) n
    rw [ih] at E
    push_cast
    apply (eq_div_iff (by positivity)).2
    field_simp [show 2*(n:ℚ)+1≠0 by positivity] at E
    nlinarith

theorem closed {S:ℚ→ℕ→ℚ} (L:MellinLaw S) (n m:ℕ) (allowed:m≤n):halfRow S n m=weight n m:=by
  induction m with
  | zero=>simp only [halfRow,Nat.cast_zero,zero_add,pow_zero,weight,base L];field_simp (disch:=positivity) <;> ring
  | succ m ih=>
    rw [weight]
    apply (eq_div_iff (gap_pos allowed).ne').2
    rw [←ih (by omega)]
    linear_combination radial L n m

def projected {d:ℕ} (n:ℕ) (q:Fin d→ℚ):ℚ:=∑i:Fin d,9*q i*weight n (i.val+1)

theorem reduce {S:ℚ→ℕ→ℚ} (L:MellinLaw S) {d n:ℕ} (q:Fin d→ℚ) (reg:d≤n)
    (measure:∀i:Fin d,MellinOddKKHalfSpinProjection.angularW n (i.val+1)=halfRow S n (i.val+1)):
    MellinOddKKHalfSpinProjection.shadow n q=projected n q:=by
  unfold MellinOddKKHalfSpinProjection.shadow projected
  apply sum_congr rfl;intro i _
  rw [measure,closed L _ _ (by have:=i.isLt;omega)]
#print axioms shift
#print axioms closed
end AdS4CFT3.MellinKOneClosedSpinWeights
