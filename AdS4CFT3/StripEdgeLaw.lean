import AdS4CFT3.StripEdgeChart
import AdS4CFT3.S3WeylDensity
/-! # Dominated convergence of the full finite-particle gas at the edge
Collision hyperplanes are null by the previously established Weyl result;
no independence is assumed for the finite-T kernel. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def limitD {n:ℕ}(y:Vec n):=∏i,expo (y i)
def envelope {n:ℕ}(y:Vec n):=∏i,env (y i)
lemma nonzero_ae (n:ℕ):∀ᵐy:Vec n,∀i,y i≠0:=by
  apply ae_all_iff.mpr;intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _:Fin n=>(volume:Measure ℝ)) i).ae (show ∀ᵐt:ℝ,t≠0 by rw [ae_iff];simp)
lemma shape_limit {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ):
    ∀ᵐy:Vec n,Tendsto (fun T=>shape k a T y) atTop (𝓝 (limitD y)):=by
  filter_upwards [AdS4CFT3.OneLoop.Weyl.regular_ae n,nonzero_ae n] with y hy hn
  have hc:Tendsto (fun T=>pairProd (fun i j=>core a (phase k T y i j))) atTop (𝓝 1):=by
    unfold pairProd
    have hi(i:Fin n):Tendsto (fun T=>∏j∈Finset.univ.filter (i<·),core a (phase k T y i j)) atTop (𝓝 (∏_j∈Finset.univ.filter (i<·),(1:ℝ))):=by
      apply tendsto_finsetProd;intro j hj
      have hn:=((Finset.mem_filter.mp hj).2).ne'
      apply core_limit
      exact div_ne_zero (sub_ne_zero.mpr (fun h=>hn (hy h))) (by exact_mod_cast hk.ne')
    simpa using tendsto_finsetProd Finset.univ (fun i _=>hi i)
  have hs:=tendsto_finsetProd Finset.univ (fun (i:Fin n) _=>soft_limit (hn i))
  simpa only [shape,limitD,mul_one] using hs.mul hc
lemma shape_bounds {n:ℕ} (k:ℕ) (a:ℝ) {T:ℝ} (hT:1≤T) (y:Vec n):
    0≤shape k a T y ∧ shape k a T y≤envelope y:=by
  have hs:0≤∏i,soft T (y i):=Finset.prod_nonneg fun _ _=>(soft_bounds hT _).1
  have hp:0≤pairProd (fun i j=>core a (phase k T y i j)):=Finset.prod_nonneg fun _ _=>Finset.prod_nonneg fun _ _=>(core_bounds _ _).1
  have h1:pairProd (fun i j=>core a (phase k T y i j))≤1:=by
    apply Finset.prod_le_one₀ (fun _ _=>Finset.prod_nonneg fun _ _=>(core_bounds _ _).1)
    intro i _;exact Finset.prod_le_one₀ (fun _ _=>(core_bounds _ _).1) (fun _ _=>(core_bounds _ _).2)
  exact ⟨mul_nonneg hs hp,(mul_le_of_le_one_right hs h1).trans (Finset.prod_le_prod₀ (fun _ _=>(soft_bounds hT _).1) (fun _ _=>(soft_bounds hT _).2))⟩
lemma density_bounds {n:ℕ} (y:Vec n):0≤limitD y ∧ limitD y≤envelope y:=by
  have h(t:ℝ):0≤expo t ∧ expo t≤env t:=by
    by_cases ht:0<t
    · simp [expo,show t∈Ioi 0 from ht,env,abs_of_pos ht,(exp_pos _).le]
    · simp [expo,show t∉Ioi 0 from ht,env,(exp_pos _).le]
  exact ⟨Finset.prod_nonneg fun _ _=>(h _).1,Finset.prod_le_prod₀ (fun _ _=>(h _).1) (fun _ _=>(h _).2)⟩
lemma density_meas (n:ℕ):Measurable (@limitD n):=by
  have h:Measurable expo:=Measurable.indicator (by fun_prop) measurableSet_Ioi
  exact Finset.measurable_fun_prod _ (fun i _=>h.comp (measurable_pi_apply i))
lemma envelope_int (n:ℕ):Integrable (@envelope n):=Integrable.fintype_prod (f:=fun (_:Fin n)=>env) (fun _=>env_int)
lemma density_mass (n:ℕ):(∫y:Vec n,limitD y)=1:=by
  unfold limitD;rw [integral_fintype_prod_volume_eq_pow,expo_mass,one_pow]
lemma shape_cont (n k:ℕ) (a T:ℝ):Continuous (@shape n k a T):=by
  unfold shape pairProd core soft phase;fun_prop (disch:=intros;positivity)
theorem integral_test {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ) (f:Vec n→ℝ)
    (hf:Measurable f) {C:ℝ} (hC:∀y,|f y|≤C):
    Tendsto (fun T=>∫y:Vec n,f y*shape k a T y) atTop (𝓝 (∫y:Vec n,f y*limitD y)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun y=>C*envelope y)
  · exact .of_forall fun T=>(hf.mul (shape_cont n k a T).measurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    apply Filter.Eventually.of_forall;intro y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shape_bounds k a hT y).1]
    exact mul_le_mul (hC y) (shape_bounds k a hT y).2 (shape_bounds k a hT y).1 ((abs_nonneg _).trans (hC y))
  · exact (envelope_int n).const_mul C
  · filter_upwards [shape_limit hk n a] with y hy;exact hy.const_mul _
theorem mass_limit {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ):
    Tendsto (fun T=>∫y:Vec n,shape k a T y) atTop (𝓝 1):=by
  simpa only [one_mul,density_mass] using integral_test hk n a (fun _=>1) measurable_const (C:=1) (by simp)
end AdS4CFT3.MassGas.Edge
