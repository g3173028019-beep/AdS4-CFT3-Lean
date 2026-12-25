import AdS4CFT3.MellinOddKKSixthRawLimit
import AdS4CFT3.MellinMixedKKAngularMomentPrimitive
/-!
# Strict two-sided finite-shell tests of the independently normalized cut

The true six-step CFT stencil retains a large finite-charge drift.
For its source-calibrated formula, two neighboring probes bracket the
11D limit without treating either finite probe as the limiting value.
The lower bound is the first Richardson cancellation; subtracting the
known leading drift from the nearer single probe gives a better upper
bound. Coefficient-sign certificates use the shifted physical charge
b≥0; no positivity of a formal spectral measure is assumed.
-/
namespace AdS4CFT3.MellinOddKKSixthFiniteBrackets
open MellinMixedKKAngularMomentPrimitive (Row eval add scale product power eval_add eval_scale eval_product eval_power)
open MellinOddKKSixthSevenRawBins (calibrated)
noncomputable section

def mass (s:ℕ):Row:=[(s:ℚ)+6,1]
def factor (s:ℕ) (c:ℚ):Row:=[2*((s:ℚ)+6)+c,2]
def factors:List Row→Row
  | []=>[1]
  | h::t=>product h (factors t)
def D (s:ℕ):Row:=factors (([-7,-5,-3,-1,-1,1,1,3,3]:List ℚ).map (factor s))
def N (s:ℕ):Row:=
  let x:=mass s
  scale 15360 (product (power (add x [2]) 6)
    (add (scale 4184 (power x 3)) (add (scale 3340 (power x 2)) (add (scale 1018 x) [-2107]))))
def diff (U V:Row):Row:=add U (scale (-1) V)
def drop:Row:=diff (product (N 0) (D 1)) (product (N 1) (D 0))
def lowerGap:Row:=add (scale 125520 (product (D 0) (D 1)))
  (diff (product (mass 0) (product (N 0) (D 1))) (product (mass 1) (product (N 1) (D 0))))
def upperGap:Row:=diff (product (mass 0) (N 0)) (product (add (scale 125520 (mass 0)) [2171280]) (D 0))
def certificate (r:Row):Bool:=decide (0<r.headD 0) && r.all (fun c=>decide (0≤c))
theorem coefficients:certificate drop=true ∧ certificate lowerGap=true ∧ certificate upperGap=true:=by decide +kernel
theorem nonnegative {r:Row} (R:r.all (fun c=>decide (0≤c))=true) {u:ℝ} (hu:0≤u):0≤eval r u:=by
  induction r with
  | nil=>simp [eval]
  | cons a r ih=>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at R
    exact add_nonneg (by exact_mod_cast R.1) (mul_nonneg hu (ih R.2))
theorem positive {r:Row} (R:certificate r=true) {u:ℝ} (hu:0≤u):0<eval r u:=by
  cases r with
  | nil=>simp [certificate] at R
  | cons a r=>
    simp only [certificate,List.headD_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at R
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast R.1) (mul_nonneg hu (nonnegative R.2.2 hu))

def den (x:ℝ):ℝ:=(2*x-7)*(2*x-5)*(2*x-3)*(2*x-1)^2*(2*x+1)^2*(2*x+3)^2
def num (x:ℝ):ℝ:=15360*(x+2)^6*(4184*x^3+3340*x^2+1018*x-2107)
theorem dval (s:ℕ) (b:ℝ):eval (D s) b=den (b+s+6):=by
  simp only [D,factors,List.map_cons,List.map_nil,eval_product,eval,factor]
  push_cast;unfold den;ring
theorem nval (s:ℕ) (b:ℝ):eval (N s) b=num (b+s+6):=by
  simp only [N,eval_add,eval_scale,eval_power,eval_product,mass,eval]
  push_cast;unfold num;ring
theorem regular {v:ℝ} (hv:0≤v):0<den (v+6):=by
  unfold den;positivity [show 0<2*(v+6)-7 by linarith,show 0<2*(v+6)-5 by linarith,
    show 0<2*(v+6)-3 by linarith,show 0<2*(v+6)-1 by linarith]

def probe (b:ℕ):ℝ:=(calibrated b:ℝ)
def lower (b:ℕ):ℝ:=((b:ℝ)+7)*probe (b+1)-((b:ℝ)+6)*probe b
def upper (b:ℕ):ℝ:=probe b-2171280/(1001*((b:ℝ)+6))
theorem evaluate (b s:ℕ):probe (b+s)=eval (N s) b/(1001*eval (D s) b):=by
  rw [probe,MellinOddKKSixthRawLimit.raw_formula,dval,nval]
  unfold MellinOddKKSixthRawLimit.closed num den;push_cast;simp only [mul_assoc]

theorem bracketing (b:ℕ):lower b<125520/1001 ∧ 125520/1001<upper b ∧ upper b<probe b ∧ probe (b+1)<probe b:=by
  have Z:probe b=eval (N 0) b/(1001*eval (D 0) b):=by simpa using evaluate b 0
  have O:=evaluate b 1
  let x:ℝ:=(b:ℝ)
  have H:0≤x:=Nat.cast_nonneg _
  have F:0<eval (D 0) x:=by rw [dval];simp;exact regular H
  have G:0<eval (D 1) x:=by rw [dval];exact regular (by positivity)
  have M:0<x+6:=by positivity
  have hi:=positive coefficients.2.2 H
  have lo:=positive coefficients.2.1 H
  have dk:=positive coefficients.1 H
  simp only [drop,lowerGap,upperGap,diff,eval_add,eval_product,eval_scale,mass,eval] at lo hi dk
  push_cast at lo hi dk
  change lower b<_ ∧ _<upper b ∧ upper b<_ ∧ _<_
  unfold upper lower
  rw [Z,O]
  change (x+7)*_-(x+6)*_<_ ∧ _<_ ∧ _<_ ∧ _<_
  dsimp only [x] at F G M lo hi dk ⊢
  refine ⟨?_,?_,?_,?_⟩
  · field_simp (disch:=positivity) [F,G];nlinarith only [lo]
  · field_simp (disch:=positivity) [F,M];nlinarith only [hi]
  · linarith [show 0<2171280/(1001*((b:ℝ)+6)) by positivity]
  · field_simp (disch:=positivity) [F,G];nlinarith only [dk]
#print axioms bracketing
end
end AdS4CFT3.MellinOddKKSixthFiniteBrackets
