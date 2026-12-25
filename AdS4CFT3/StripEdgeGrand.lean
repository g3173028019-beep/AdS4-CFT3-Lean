import AdS4CFT3.StripEdgeGrandTerms
import Mathlib.Probability.Distributions.Poisson.Basic
/-! # Resummed ABJM gas: Poisson rank and arbitrary marked configurations
Rank is summed before the source limit. The uniform factorial bound is
needed; merely collecting the fixed-rank limits would not justify it. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Grand
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
abbrev Test:=∀n:ℕ,Vec n→ℝ
def numerator (k:ℕ)(m z T:ℝ)(F:Test):=∑'n:ℕ,term k n m z T (F n)
def Xi (k:ℕ)(m z T:ℝ):=∑'n:ℕ,(z/T)^n*(Mixed.sourceZ k n m (Complex.I*w T)).re
def expct (k:ℕ)(m z T:ℝ)(F:Test):=numerator k m z T F/Xi k m z T
lemma one_term {k:ℕ} (hk:0<k) (n:ℕ) (m z:ℝ) {T:ℝ} (hT:1≤T):
    term k n m z T (fun _=>1)=(z/T)^n*(Mixed.sourceZ k n m (Complex.I*w T)).re:=by
  letI:=LDP.probability hk n m (admissible hT)
  simp [term,expect]
lemma sum_exists {k:ℕ} (hk:0<k) (m:ℝ) {z T:ℝ} (hz:0≤z) (hT:1≤T)
    (F:Test) {C:ℝ} (hC:∀n y,|F n y|≤C):Summable (fun n=>term k n m z T (F n)):=by
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial ((intensity k m z)*(∫y:ℝ,env y))|>.mul_left C) (fun n=>bound hk n m hz hT _ (hC n))
lemma Xi_pos {k:ℕ} (hk:0<k) (m:ℝ) {z T:ℝ} (hz:0≤z) (hT:1≤T):0<Xi k m z T:=by
  unfold Xi;simp_rw [←one_term hk _ m z hT]
  have hm(n:ℕ):0≤term k n m z T (fun _=>1):=by
    rw [chart_term hk n m z hT];simp only [one_mul]
    exact mul_nonneg (div_nonneg (pow_nonneg (pos_rate hk m hz) _) (by positivity)) (shape_pos hk n hT _).le
  have hfirst:0<term k 0 m z T (fun _=>1):=by
    rw [chart_term hk 0 m z hT];simpa [power] using shape_pos hk 0 hT (LDP.a m)
  exact hfirst.trans_le ((sum_exists hk m hz hT (fun _ _=>1) (C:=1) (by simp)).le_tsum 0 (fun n _=>hm n))
theorem summed {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z) (F:Test)
    (hF:∀n,Measurable (F n)) {C:ℝ} (hC:∀n y,|F n y|≤C):
    Tendsto (fun T=>numerator k m z T F) atTop
      (𝓝 (∑'n:ℕ,power (intensity k m z) n*moment n (F n))):=by
  apply tendsto_tsum_of_dominated_convergence (bound:=fun n=>C*power ((intensity k m z)*(∫y:ℝ,env y)) n)
  · exact (Real.summable_pow_div_factorial _).mul_left C
  · exact fun n=>term_limit hk n m z (F n) (hF n) (hC n)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT n;exact bound hk n m hz hT _ (hC n)
lemma one_moment(n:ℕ):moment n (fun _=>1)=1:=by simp [moment,density_mass]
theorem grand_partition {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z):
    Tendsto (Xi k m z) atTop (𝓝 (exp (intensity k m z))):=by
  have H:=summed hk m hz (fun _ _=>1) (fun _=>measurable_const) (C:=1) (by simp)
  simp only [one_moment,mul_one,series] at H
  apply H.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  unfold Xi numerator;simp_rw [one_term hk _ m z hT]
theorem marked_limit {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z) (F:Test)
    (hF:∀n,Measurable (F n)) {C:ℝ} (hC:∀n y,|F n y|≤C):
    Tendsto (fun T=>expct k m z T F) atTop
      (𝓝 (∑'n:ℕ,(exp (-(intensity k m z))*power (intensity k m z) n)*moment n (F n))):=by
  have H:=(summed hk m hz F hF hC).div (grand_partition hk m hz) (exp_pos _).ne'
  have he:(∑'n:ℕ,(exp (-(intensity k m z))*power (intensity k m z) n)*moment n (F n))=
      (∑'n:ℕ,power (intensity k m z) n*moment n (F n))/exp (intensity k m z):=by
    simp_rw [mul_assoc,tsum_mul_left,exp_neg,div_eq_inv_mul]
  rw [he];exact H
def rankProb (k n:ℕ)(m z T:ℝ):=(z/T)^n*(Mixed.sourceZ k n m (Complex.I*w T)).re/Xi k m z T
theorem poisson_rank {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {z:ℝ} (hz:0≤z):
    Tendsto (rankProb k n m z) atTop (𝓝 ((poissonMeasure ⟨intensity k m z,pos_rate hk m hz⟩).real {n})):=by
  have H:=(term_limit hk n m z (fun _=>1) measurable_const (C:=1) (by simp)).div (grand_partition hk m hz) (exp_pos _).ne'
  rw [one_moment,mul_one] at H
  let rate:NNReal:=⟨intensity k m z,pos_rate hk m hz⟩
  change Tendsto _ atTop (𝓝 ((poissonMeasure rate).real {n}))
  rw [poissonMeasure_real_singleton rate n]
  change Tendsto _ atTop (𝓝 (exp (-(intensity k m z))*(intensity k m z)^n/(n.factorial:ℝ)))
  rw [show exp (-(intensity k m z))*(intensity k m z)^n/(n.factorial:ℝ)=power (intensity k m z) n/exp (intensity k m z) by unfold power;rw [exp_neg];ring]
  apply H.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  change term k n m z T _/_=_;rw [one_term hk n m z hT];rfl
end AdS4CFT3.MassGas.Edge.Grand
