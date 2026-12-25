import AdS4CFT3.ThermalHairBaldBFZeroBalancedSeriesJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strong logarithmic normal trace of the actual scalar series

The zero-balanced weighted coefficients approach K with an O(1/n)
tail. Bounding their nonnegative deficit by the logarithmic power
series gives an explicit O((1-x)|log(1-x)|) error for (1-x)F′.
Consequently the error times log(1-x) tends to zero. This is the
second strong BF trace required by the physical mixed boundary
condition, not just convergence of a formal derivative coefficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def deficit (c q : ℝ) (n : ℕ):=logCoefficient c q-weighted c q n
def normalError (c q x : ℝ):=(1-x)*waveD c q x-logCoefficient c q

theorem normal_deficit_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (xp : 0<x) (x1 : x<1):
    Summable (fun n=>deficit c q n*x^n):=by
  have A:Summable (fun n : ℕ=>logCoefficient c q*x^n):=(summable_geometric_of_lt_one xp.le x1).mul_left _
  have B:=waveD_summable (x:=x) cp qp (by simpa [abs_of_pos xp] using x1)
  apply (A.sub B).congr
  intro n;dsimp [deficit];ring

theorem error_split {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (xp : 0<x) (x1 : x<1):
    normalError c q x= -(1-x)*(∑'n : ℕ,deficit c q n*x^n):=by
  have A:Summable (fun n : ℕ=>logCoefficient c q*x^n):=(summable_geometric_of_lt_one xp.le x1).mul_left _
  have B:=waveD_summable (x:=x) cp qp (by simpa [abs_of_pos xp] using x1)
  have e:(∑'n : ℕ,deficit c q n*x^n)=logCoefficient c q*(1-x)⁻¹-waveD c q x:=by
    have h:(fun n : ℕ=>deficit c q n*x^n)=(fun n=>logCoefficient c q*x^n-weighted c q n*x^n):=by
      funext n;unfold deficit;ring
    rw [h,A.tsum_sub B,tsum_mul_left,tsum_geometric_of_lt_one xp.le x1];rfl
  rw [e];dsimp [normalError];field_simp [sub_ne_zero.mpr (ne_of_gt x1)] <;> ring

theorem log_series_divided {x : ℝ} (xp : 0<x) (x1 : x<1):
    Summable (fun n : ℕ=>x^n/((n:ℝ)+1)) ∧
      (∑'n : ℕ,x^n/((n:ℝ)+1))= -log (1-x)/x:=by
  have L:=Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by simpa [abs_of_pos xp] using x1)
  have B:=L.div_const x
  have q:(fun n : ℕ=>x^(n+1)/((n:ℝ)+1)/x)=(fun n : ℕ=>x^n/((n:ℝ)+1)):=by
    funext n;rw [pow_succ];field_simp [xp.ne'] <;> ring
  rw [q] at B
  exact ⟨B.summable,B.tsum_eq⟩

theorem deficit_sum_bound {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (xp : 0<x) (x1 : x<1):
    0≤∑'n : ℕ,deficit c q n*x^n ∧
    (∑'n : ℕ,deficit c q n*x^n)≤logCoefficient c q*q*(-log (1-x)/x):=by
  have s:=normal_deficit_summable cp qp xp x1
  have t:=log_series_divided xp x1
  have nn(n : ℕ):0≤deficit c q n*x^n:=mul_nonneg (sharp_tail_bound cp qp n).1 (pow_nonneg xp.le _)
  refine ⟨tsum_nonneg nn,?_⟩
  rw [←t.2,←t.1.tsum_mul_left]
  apply s.tsum_le_tsum _ (t.1.mul_left _)
  intro n
  have k:=(sharp_tail_bound cp qp n).2
  calc deficit c q n*x^n≤(logCoefficient c q*q/((n+1:ℕ):ℝ))*x^n:=
          mul_le_mul_of_nonneg_right k (pow_nonneg xp.le _)
    _=_:=by push_cast;ring

theorem strong_error_bound {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (xp : 0<x) (x1 : x<1):
    |log (1-x)*normalError c q x|≤logCoefficient c q*q*((1-x)*(log (1-x))^2/x):=by
  have Q:=deficit_sum_bound cp qp xp x1
  have n:0≤1-x:=(sub_pos.mpr x1).le
  have l:log (1-x)≤0:=log_nonpos n (by linarith)
  rw [error_split cp qp xp x1,abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos l (mul_nonpos_of_nonpos_of_nonneg (by linarith) Q.1))]
  have d:=mul_le_mul_of_nonneg_left Q.2 (mul_nonneg (neg_nonneg.mpr l) n)
  calc log (1-x)*(-(1-x)*(∑'n : ℕ,deficit c q n*x^n))=
      -log (1-x)*(1-x)*(∑'n : ℕ,deficit c q n*x^n):=by ring
    _≤_:=by
      convert d using 1
      ring

theorem sub_to_positive_zero : Tendsto (fun x : ℝ=>1-x) (𝓝[<](1:ℝ)) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r : ℝ=>r) (𝓝[<]1) (𝓝 1))
  · have h:∀ᶠ x in 𝓝[<](1:ℝ),x∈Iio (1:ℝ):=self_mem_nhdsWithin
    exact h.mono (fun x hx=>show 1-x∈Ioi (0:ℝ) from sub_pos.mpr (show x<1 from hx))

theorem logarithmic_squared_tail :
    Tendsto (fun x : ℝ=>(1-x)*(log (1-x))^2/x) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have e:=((tendsto_log_mul_rpow_nhdsGT_zero (r:=1/2) (by norm_num)).comp sub_to_positive_zero).pow 2
  have A:Tendsto (fun x : ℝ=>(1-x)*(log (1-x))^2) (𝓝[<]1) (𝓝 0):=by
    apply (show Tendsto (fun x : ℝ=>(log (1-x)*(1-x)^(1/2:ℝ))^2) (𝓝[<]1) (𝓝 0) by simpa [Function.comp_def] using e).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)) (a:=1)] with x h
    have hx:0≤1-x:=sub_nonneg.mpr (show x<1 from h).le
    rw [mul_pow,←Real.sqrt_eq_rpow,Real.sq_sqrt hx];ring
  have j:=A.div (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ=>x) (𝓝[<]1) (𝓝 1)) one_ne_zero
  change Tendsto (fun x : ℝ=>(1-x)*log (1-x)^2/x) (𝓝[<]1) (𝓝 (0/1)) at j
  simpa only [zero_div] using j

theorem actual_strong_normal {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    Tendsto (fun x=>log (1-x)*normalError c q x) (𝓝[<](1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ (by
    simpa using logarithmic_squared_tail.const_mul (logCoefficient c q*q))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x h
  simpa [Real.norm_eq_abs] using strong_error_bound cp qp h.1 h.2

#print axioms actual_strong_normal
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
