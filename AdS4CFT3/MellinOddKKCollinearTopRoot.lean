import AdS4CFT3.MellinOddKKMarkedShellSpinBand
/-!
# Extract the highest standard collinear wave at one exact polynomial root

The physical bounded Taylor polynomial is expressed in the proved
basis wave B D k = x↓k (B+x+k)_{D-k}. At x*=1−B−D all
lower basis waves vanish. The surviving top coefficient is
therefore a single evaluation divided by the nonzero falling
polynomial. This is exact algebra at a rational auxiliary node,
not an extension of a sampled physical Taylor series to x<0.
-/
namespace AdS4CFT3.MellinOddKKCollinearTopRoot
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch poch_neg_nat)
open MellinOddKKCollinearRationalBasis (wave coefficient spans)
open MellinOddKKMarkedCollinearPolynomial (rising)
noncomputable section

def point (B:ℚ) (D:ℕ):ℚ:=1-B-D

theorem rising_eval (a x:ℚ) (k:ℕ):(rising a k).eval x=poch (a+x) k:=by
  simp only [rising,eval_comp,eval_add,eval_C,eval_X,MellinOddKKDescendantColumnProfile.evaluatedPoch]

theorem lower_zero (B:ℚ) (D k:ℕ) (K:k<D):
    (wave B D k).eval (point B D)=0:=by
  unfold wave
  rw [eval_mul,rising_eval]
  have E:B+(k:ℚ)+point B D=-((D-k-1:ℕ):ℚ):=by
    unfold point
    rw [Nat.cast_sub (by omega:1≤D-k),Nat.cast_sub (by omega:k≤D)]
    push_cast;ring
  rw [E,poch_neg_nat (by omega:D-k-1<D-k),mul_zero]

theorem falling_nonzero {x:ℚ} (hx:x<0) (n:ℕ):(descPochhammer ℚ n).eval x≠0:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [descPochhammer_succ_eval]
    exact mul_ne_zero ih (ne_of_lt (by linarith [Nat.cast_nonneg (α:=ℚ) n]))

theorem highest_nonzero {B:ℚ} (HB:0<B) (D:ℕ):
    (wave B D D).eval (point B D)≠0:=by
  unfold wave
  rw [eval_mul,rising_eval,Nat.sub_self,poch,mul_one]
  cases D with
  | zero=>simp
  | succ D=>
    apply falling_nonzero
    unfold point;push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) D]

theorem top {B:ℚ} (HB:0<B) (D:ℕ) (p:ℚ[X]) (hp:p.natDegree≤D):
    coefficient B D p D=p.eval (point B D)/(wave B D D).eval (point B D):=by
  have E:=congrArg (fun x:ℚ[X]=>x.eval (point B D)) (spans HB D p hp)
  simp only [MellinOddKKDescendantTaylorPolynomial.eval_fin,eval_mul,eval_C] at E
  rw [sum_eq_single D] at E
  · exact (eq_div_iff (highest_nonzero HB D)).mpr E.symm
  · intro k hk ne
    rw [lower_zero _ _ _ (by have:=mem_range.mp hk;omega),mul_zero]
  · intro h;exfalso
    exact h (mem_range.mpr (by omega))

#print axioms top
end
end AdS4CFT3.MellinOddKKCollinearTopRoot
