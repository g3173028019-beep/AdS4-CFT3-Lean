import AdS4CFT3.MellinOddRROddSevenActualWallis
import AdS4CFT3.MellinOddRROddSevenPositiveColumns
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# Current half-parameter Gauss tower from its exact telescoper

The same actual rational weight a(t,k) as the RR positive
columns obeys a one-step telescoping identity. Mathlib
Wallis fixes the base limit and successive positive factorial
shifts send the boundary to zero. Thus every integer
Gauss column required by the RR Barnes tower is proved.
-/
namespace AdS4CFT3.MellinOddRROddSevenActualGauss
open Real Filter Finset
open scoped Topology
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddSevenPositiveColumns (a lower)
open MellinOddRROddAnalyticInputs (WallisInput GaussInput)
noncomputable section

theorem nonnegative (t k:ℕ):0≤(a t k:ℝ):=by unfold a;push_cast;positivity

theorem diff (t k:ℕ):((k:ℚ)+1)*a t (k+1)-k*a t k=
    ((t:ℚ)+1/2)^2*a (t+1) k-t*a t k:=by
  unfold a
  rw [poch,Nat.factorial_succ,show k+1+t=(k+t)+1 by omega,
    show k+(t+1)=(k+t)+1 by omega,Nat.factorial_succ (k+t)]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem telescopes (t K:ℕ):((t:ℚ)+1/2)^2*(∑k∈range K,a (t+1) k)=
    K*a t K+t*(∑k∈range K,a t k):=by
  induction K with
  | zero=>simp
  | succ K ih=>
    rw [sum_range_succ,sum_range_succ,mul_add,ih]
    push_cast
    linear_combination -(diff t K)

theorem lower_real (t k:ℕ):(a (t+1) k:ℝ)=(a t k:ℝ)/((k:ℝ)+t+1):=by
  have H:=congrArg (fun q:ℚ=>(q:ℝ)) (lower k t)
  push_cast at H
  apply (eq_div_iff (by positivity)).2
  unfold a
  push_cast
  linear_combination H

theorem wallis_as_row :Tendsto (fun k:ℕ=>(k:ℝ)*(a 0 k:ℝ)) atTop (𝓝 (1/π)):=by
  have W:=MellinOddRROddSevenActualWallis.actual
  unfold WallisInput at W
  unfold a
  push_cast
  simp only [Nat.add_zero,←pow_two,mul_div_assoc]
  convert W using 1
  funext k;ring

theorem boundary (t:ℕ):Tendsto (fun k:ℕ=>(k:ℝ)*(a (t+1) k:ℝ)) atTop (𝓝 0):=by
  have D (u:ℕ):Tendsto (fun k:ℕ=>(k:ℝ)+u+1) atTop atTop:=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(u:ℝ)))).atTop_add
      (tendsto_const_nhds (x:=(1:ℝ)))
  induction t with
  | zero=>simpa only [lower_real,mul_div_assoc,Nat.cast_zero,add_zero] using wallis_as_row.div_atTop (D 0)
  | succ t ih=>simpa only [lower_real,mul_div_assoc] using ih.div_atTop (D (t+1))

theorem prefix_sum (t K:ℕ):
    ∑k∈range K,(a (t+1) k:ℝ)=
      ((K:ℝ)*(a t K:ℝ)+t*(∑k∈range K,(a t k:ℝ)))/((t:ℝ)+1/2)^2:=by
  have H:=congrArg (fun q:ℚ=>(q:ℝ)) (telescopes t K)
  push_cast at H
  apply (eq_div_iff (by positivity)).2
  unfold a
  push_cast
  linear_combination H

def S (t:ℕ):ℝ:=Gamma ((t:ℝ)+1)/Gamma ((t:ℝ)+3/2)^2

theorem S_succ (t:ℕ):S (t+1)=((t:ℝ)+1)*S t/((t:ℝ)+3/2)^2:=by
  unfold S;push_cast
  rw [show (t:ℝ)+1+3/2=(t+3/2)+1 by ring,
    Gamma_add_one (by positivity:(t:ℝ)+3/2≠0),
    Gamma_add_one (by positivity:(t:ℝ)+1≠0)]
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev]
  ring

theorem summed (t:ℕ):HasSum (fun k:ℕ=>(a (t+1) k:ℝ)) (S t):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k=>nonnegative (t+1) k) _).2
  induction t with
  | zero=>
    have B:S 0=4/π:=by
      unfold S
      norm_num only [Nat.cast_zero,zero_add,Gamma_one]
      rw [show (3/2:ℝ)=1/2+1 by ring,Gamma_add_one (by norm_num),
        Gamma_one_half_eq,mul_pow,sq_sqrt pi_pos.le]
      ring
    rw [B]
    simp only [prefix_sum 0,Nat.cast_zero,zero_mul,add_zero,zero_add]
    convert (wallis_as_row.div_const ((1/2:ℝ)^2)) using 2 <;> ring
  | succ t ih=>
    simp only [prefix_sum (t+1)]
    have T:=((boundary t).add ((tendsto_const_nhds (x:=((t+1:ℕ):ℝ))).mul ih)).div_const
      ((((t+1:ℕ):ℝ)+1/2)^2)
    rw [S_succ]
    convert T using 2 <;> push_cast <;> ring

theorem actual :GaussInput:=by
  intro t
  have H:=summed t
  unfold S a at H
  push_cast at H
  simpa only [Nat.add_assoc] using H

#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenActualGauss
