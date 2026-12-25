import AdS4CFT3.GaussianMirrorKernel
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Central-limit law for the actual ABJM localization charge
X_N=−Σxᵢ/2 under the original unperturbed normalized matrix measure, with
normalization N^{3/4}. The limiting Gaussian variance is the independently
calculated stress susceptibility π√(2k)/3. -/
noncomputable section
namespace AdS4CFT3.MassGas.Fluctuation
open AdS4CFT3.MassGas Oscillatory QuantumGas Spectral Mirror Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

def scaleVar (k:ℕ) : ℝ≥0 := ⟨Tilt.rate k,by unfold Tilt.rate;positivity⟩
def charge (n:ℕ) (x:Vec n) := (sqrt (Tilt.size n))⁻¹*observable x
lemma shape_expect {k:ℕ} (hk:0<k) (a:ℝ) : Tendsto (fun n=>∫x:Vec n,shapeN k a x ∂ensemble k n) atTop (𝓝 (exp (-(a^2)*(2*v k 0)))) := by
  apply expectation hk _ _ (fun n=>(shape_smooth n).continuous.measurable.comp (measurable_const.prodMk (point_cont n k).measurable)) (integrand_limit hk a)
    (C:=1+|exp (-(a^2)*(2*v k 0))|) (d:=0)
  exact .of_forall fun n x=>by
    rw [pow_zero,mul_one];apply (abs_sub _ _).trans
    change |shapeN k a x|+_≤_
    rw [abs_of_nonneg (shapeN_bound k a x).1.le]
    exact add_le_add_left (shapeN_bound k a x).2 _

lemma characteristic_real {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) : charFun (law k n) m=(normPartition k n m:ℂ) := by
  have := law_prob hk n
  rw [normPartition,Complex.ofReal_div,partition_real,partition_real,char_representation hk,char_representation hk,charFun_zero]
  simp only [probReal_univ,Complex.ofReal_one,mul_one]
  field_simp [show (fredholmCoefficient k n:ℂ)≠0 by exact_mod_cast (fredholm_pos hk n).ne']

theorem characteristic_limit {k:ℕ} (hk:0<k) (t:ℝ) :
    Tendsto (fun n:ℕ=>charFun ((ensemble k n).map (charge n)) t) atTop
      (𝓝 (Complex.exp (-(Tilt.rate k:ℂ)*(t:ℂ)^2/2))) := by
  let a:ℝ:=(-π/2)*t
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (shape_expect hk a)
  have he : ((exp (-(a^2)*(2*v k 0)):ℝ):ℂ)=Complex.exp (-(Tilt.rate k:ℂ)*(t:ℂ)^2/2) := by
    rw [Complex.ofReal_exp];congr 1
    suffices h:-(a^2)*(2*v k 0)= -(Tilt.rate k)*t^2/2 by exact_mod_cast h
    unfold a Tilt.rate;rw [Centered.spectral_prefactor hk];field_simp [pi_pos.ne']
  rw [←he];apply H.congr;intro n
  rw [show charge n=(fun x=>(sqrt (Tilt.size n))⁻¹*observable x) by rfl,charFun_map_mul_comp (@obs_cont n).measurable.aemeasurable,
    ←show law k n=(ensemble k n).map observable from rfl,characteristic_real hk,normalized hk]
  apply congrArg Complex.ofReal;apply integral_congr_ae;exact .of_forall fun x=>by
    unfold shapeN source a;congr 2;ring

/-- Weak convergence, not only agreement of the first four moments. -/
theorem central_limit {k:ℕ} (hk:0<k) :
    letI : ∀n,IsProbabilityMeasure (ensemble k n):=probability hk
    TendstoInDistribution charge atTop (id:ℝ→ℝ) (ensemble k) (gaussianReal 0 (scaleVar k)) := by
  letI : ∀n,IsProbabilityMeasure (ensemble k n):=probability hk
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n;exact (continuous_const.mul (@obs_cont n)).measurable.aemeasurable
  · exact measurable_id.aemeasurable
  · intro t;rw [Measure.map_id,charFun_gaussianReal]
    have he: (t:ℂ)*(0:ℝ)*Complex.I-((scaleVar k:ℝ):ℂ)*(t:ℂ)^2/2= -(Tilt.rate k:ℂ)*(t:ℂ)^2/2 := by change (t:ℂ)*0*Complex.I-(Tilt.rate k:ℂ)*(t:ℂ)^2/2= _;ring
    rw [he];exact characteristic_limit hk t

end AdS4CFT3.MassGas.Fluctuation
