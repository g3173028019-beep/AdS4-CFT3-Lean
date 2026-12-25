import AdS4CFT3.ThermalHairBaldBFRobinCoefficientContinuity
import AdS4CFT3.ThermalHairBaldBFZeroBalancedFinitePart

/-!
# Independent exact consistency with the elementary λ=1/4,z=1 mode

The general series construction must reproduce the explicitly verified
elementary Robin instability. At λ=1/4,z=1 the weighted sequence is
(n+1)/(n+2), hence K=1, its finite response is zero, and the
physical ratio is exactly log μ. This checks normalization and
the sign of the finite BF response without numerical evaluation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem elementary_weighted (n : ℕ):weighted 2 1 n=1-1/((n+2:ℕ):ℝ):=by
  induction n with
  | zero=>norm_num [weighted]
  | succ n ih=>
    rw [weighted,ih];push_cast
    field_simp <;> ring

theorem elementary_log_coefficient:logCoefficient 2 1=1:=by
  have a:=weighted_limit (c:=2) (q:=1) (by norm_num) (by norm_num)
  have t:Tendsto (fun n : ℕ=>((n:ℝ)+2)) atTop atTop:=by
    apply tendsto_atTop.mpr;intro x
    obtain ⟨N,h⟩:=exists_nat_gt x
    exact (eventually_ge_atTop N).mono (fun n hn=>by
      have j: (N:ℝ)≤n:=by exact_mod_cast hn
      linarith)
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp t))
  have e:Tendsto (weighted 2 1) atTop (𝓝 1):=by
    apply (show Tendsto (fun n : ℕ=>1-1/((n:ℝ)+2)) atTop (𝓝 1) by
      simpa [Function.comp_def,one_div] using H).congr'
    filter_upwards with n;rw [elementary_weighted];push_cast;rfl
  exact tendsto_nhds_unique a e

theorem elementary_remainder (n : ℕ):
    remainderCoeff 2 1 n= -(1/((n+1:ℕ):ℝ)-1/((n+2:ℕ):ℝ)):=by
  rw [remainderCoeff,elementary_weighted,elementary_log_coefficient,telescope]
  ring

theorem elementary_partial_sum (N : ℕ):
    ∑ n∈Finset.range N,remainderCoeff 2 1 n= -1+1/((N+1:ℕ):ℝ):=by
  induction N with
  | zero=>norm_num
  | succ N ih=>
    rw [Finset.sum_range_succ,ih,elementary_remainder N]
    push_cast;ring

theorem elementary_finite_coefficient : finiteCoefficient 2 1=0:=by
  have H:=remainder_summable (c:=2) (q:=1) (by norm_num) (by norm_num)
  have t:Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop:=by
    apply tendsto_atTop.mpr;intro x
    obtain ⟨N,j⟩:=exists_nat_gt x
    exact (eventually_ge_atTop N).mono (fun n h=>by
      have k:(N:ℝ)≤n:=by exact_mod_cast h
      linarith)
  have a:=((tendsto_inv_atTop_zero.comp t).const_add (-1:ℝ))
  have b:Tendsto (fun N : ℕ=>∑n∈Finset.range N,remainderCoeff 2 1 n) atTop (𝓝 (-1)):=by
    apply (show Tendsto (fun N : ℕ=>-1+1/((N:ℝ)+1)) atTop (𝓝 (-1)) by
      simpa [Function.comp_def,one_div] using a).congr'
    filter_upwards with N
    rw [elementary_partial_sum];push_cast;rfl
  have sum:=tendsto_nhds_unique H.hasSum.tendsto_sum_nat b
  unfold finiteCoefficient;rw [sum];norm_num

theorem elementary_coupling_consistency (μ : ℝ):
    couplingRatio (1/4) μ 1=log μ:=by
  have c:cpar 1=2:=by norm_num [cpar]
  have q:productPar (1/4) 1=1:=by norm_num [productPar]
  unfold couplingRatio growthB growthK
  rw [c,q,elementary_log_coefficient,elementary_finite_coefficient]
  ring

#print axioms elementary_coupling_consistency
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
