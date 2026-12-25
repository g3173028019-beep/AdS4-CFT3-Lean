import AdS4CFT3.MellinFlatReal
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
/-! # The actual ₃F₂(1) Mellin kernel and its regularized ancillary convention -/
namespace AdS4CFT3.MellinFlatHyper
open Real Filter MellinFlatPoleMaster
noncomputable section
def poch (m:ℕ)(a:ℝ):=(ascPochhammer ℝ m).eval a
theorem pos (m:ℕ){a:ℝ}(ha:0<a):0<poch m a:=by
  induction m with
  | zero=>simp [poch]
  | succ m ih=> exact (by simpa only [poch,ascPochhammer_succ_eval] using mul_pos ih (show 0<a+(m:ℝ) by positivity))
theorem one (m:ℕ):poch m 1=(m.factorial:ℝ):=by
  induction m with
  | zero=>simp [poch]
  | succ m ih=>
    unfold poch at *;rw [ascPochhammer_succ_eval,ih,Nat.factorial_succ];push_cast;ring
theorem weights (m:ℕ):w m*poch m (3/2)=(m.factorial:ℝ):=by
  induction m with
  | zero=>simp [w_zero,poch]
  | succ m ih=>
    unfold poch at ih ⊢;rw [ascPochhammer_succ_eval,Nat.factorial_succ];push_cast
    calc w (m+1)*((ascPochhammer ℝ m).eval (3/2)*(3/2+m))=(w m*((m:ℝ)+1))*(ascPochhammer ℝ m).eval (3/2):=by
           linear_combination (ascPochhammer ℝ m).eval (3/2)/2*w_rec m
         _=((m:ℝ)+1)*m.factorial:=by linear_combination ((m:ℝ)+1)*ih
/-- Generalized hypergeometric series term, with argument 1 and all
Pochhammer symbols present; divide the series by 2-s=2(1+X). -/
def pFqTerm (X:ℝ)(m:ℕ):=poch m 1*poch m 1*poch m (1+X)/
  (poch m (3/2)*poch m (2+X)*(m.factorial:ℝ))/(2*(1+X))
theorem term_eq {X:ℝ}(hx:0≤X)(m:ℕ):pFqTerm X m=term X m:=by
  have a:=weights m
  have b:=ascPochhammer_eval_succ m (1+X)
  change (1+X)*poch m ((1+X)+1)=poch m (1+X)*(1+X+m) at b
  rw [show (1+X)+1=2+X by ring] at b
  have pp:=pos m (a:=3/2) (by norm_num)
  have qp:=pos m (a:=2+X) (by positivity)
  have mp:(m.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero m)
  unfold pFqTerm term;rw [one]
  field_simp [mp,pp.ne',qp.ne']
  linear_combination -(m.factorial:ℝ)*b - ((X+1)*poch m (2+X))*a
theorem exact_series {X:ℝ}(hx:0≤X):HasSum (pFqTerm X) (master X):=by
  simp_rw [show pFqTerm X=term X from funext (term_eq hx)];exact (MellinFlatReal.sums hx).hasSum
theorem regularized {X:ℝ}(hx:0≤X):
    Gamma (1+X)/(Gamma (3/2)*Gamma (2+X))*(2*(1+X))=4/sqrt π:=by
  rw [show (2:ℝ)+X=(1+X)+1 by ring,Gamma_add_one (by positivity),
    show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  field_simp [(Gamma_pos_of_pos (by positivity:0<1+X)).ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring
#print axioms exact_series
#print axioms regularized
end
end AdS4CFT3.MellinFlatHyper
