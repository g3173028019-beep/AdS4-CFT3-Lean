import AdS4CFT3.MellinOddRROddSevenBarnesTower
/-!
# Actual Barnes tower reciprocal Gamma tail

The outer infinite Barnes tower uses only the general
positive ratio Gamma(x+j)/Gamma(y+j), with y≥x+2.
A finite recurrence bounds the telescoper by x/(x+j),
which tends to zero; summation gives the precise historical
tail input in the current RR tower without old dependencies.
-/
namespace AdS4CFT3.MellinOddRROddSevenActualTail
open Real Filter Finset
open scoped Topology
open MellinOddRROddSevenBarnesTower (TailInput)
noncomputable section

def tail (x y:ℝ) (n:ℕ):ℝ:=Gamma (x+n)/Gamma (y-1+n)
def ratio (x y:ℝ) (n:ℕ):ℝ:=Gamma (x+n)/Gamma (y+n)

theorem tail_nonneg {x y:ℝ} (hx:0<x) (hy:x+2≤y) (n:ℕ):0≤tail x y n:=by
  have H:0<y-1+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  unfold tail
  exact div_nonneg (Gamma_pos_of_pos (by positivity)).le (Gamma_pos_of_pos H).le

theorem tail_step {x y:ℝ} (hx:0<x) (hy:x+2≤y) (n:ℕ):
    tail x y (n+1)=tail x y n*((x+n)/(y-1+n)):=by
  have H:0<y-1+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  unfold tail
  push_cast
  rw [←add_assoc,←add_assoc,Gamma_add_one (by positivity:x+(n:ℝ)≠0),Gamma_add_one H.ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bound {x y:ℝ} (hx:0<x) (hy:x+2≤y) (n:ℕ):
    tail x y n≤tail x y 0*x/(x+n):=by
  induction n with
  | zero=>simp [hx.ne']
  | succ n ih=>
    rw [tail_step hx hy]
    have N:0<x+(n:ℝ):=by positivity
    have Y:0<y-1+(n:ℝ):=by linarith
    have K:((x:ℝ)+n)/(y-1+n)≤(x+n)/(x+n+1):=by
      apply div_le_div_of_nonneg_left N.le (by positivity)
      linarith
    calc
      _≤tail x y n*((x+n)/(x+n+1)):=mul_le_mul_of_nonneg_left K (tail_nonneg hx hy n)
      _≤(tail x y 0*x/(x+n))*((x+n)/(x+n+1)):=mul_le_mul_of_nonneg_right ih (by positivity)
      _=_:=by push_cast;field_simp [N.ne'] <;> ring

theorem boundary {x y:ℝ} (hx:0<x) (hy:x+2≤y):
    Tendsto (tail x y) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>x+(n:ℝ)) atTop atTop:=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=x)) |>.congr
      (fun n=>add_comm _ _)
  have B: Tendsto (fun n:ℕ=>tail x y 0*x/(x+n)) atTop (𝓝 0):=
    (tendsto_const_nhds (x:=tail x y 0*x)).div_atTop H
  exact squeeze_zero (tail_nonneg hx hy) (bound hx hy) B

theorem step {x y:ℝ} (hx:0<x) (hy:x+2≤y) (n:ℕ):
    ratio x y n=(tail x y n-tail x y (n+1))/(y-x-1):=by
  have H:0<y-1+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have R:0<y-x-1:=by linarith
  rw [tail_step hx hy]
  unfold ratio tail
  rw [show y+(n:ℝ)=(y-1+n)+1 by ring,Gamma_add_one H.ne']
  field_simp [R.ne',H.ne',(Gamma_pos_of_pos H).ne'] <;> ring

theorem prefix_sum {x y:ℝ} (hx:0<x) (hy:x+2≤y) (N:ℕ):
    ∑n∈range N,ratio x y n=(tail x y 0-tail x y N)/(y-x-1):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,ih,step hx hy N];ring

theorem actual:TailInput:=by
  intro x y hx hy
  have Y:0<y:=by linarith
  change HasSum (ratio x y) _
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>by
    unfold ratio
    exact div_nonneg (Gamma_pos_of_pos (by positivity)).le (Gamma_pos_of_pos (by positivity)).le) _).2
  simp only [prefix_sum hx hy]
  have H:=((tendsto_const_nhds (x:=tail x y 0)).sub (boundary hx hy)).div_const (y-x-1)
  simpa [tail] using H

#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenActualTail
