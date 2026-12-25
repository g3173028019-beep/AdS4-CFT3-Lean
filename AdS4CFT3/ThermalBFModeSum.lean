import AdS4CFT3.ThermalBFTimeChart
import AdS4CFT3.ThermalGammaSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Ring.GeomSum

/-! Pairing each time-domain quasinormal exponential with its prescribed
contact subtraction gives both integrable time modes and an absolutely
convergent frequency expansion; unpaired poles would be harmonic. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bfLap (b:ℂ)(n:ℕ)(t:ℝ):ℂ:=2*Complex.exp ((-2*((n:ℂ)+b))*(t:ℂ))
def bfModePair (b:ℂ)(n:ℕ)(t:ℝ):ℂ:=bfLap b n t-bfLap 1 n t
def bfPoleTerm (b:ℂ)(n:ℕ):ℂ:=((n:ℂ)+b)⁻¹-((n:ℂ)+1)⁻¹
lemma bfLap_integral {b:ℂ}(B:0<b.re)(n:ℕ):
    IntegrableOn (bfLap b n) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),bfLap b n t)=((n:ℂ)+b)⁻¹:=by
  have X:0<((n:ℂ)+b).re:=by rw[Complex.add_re,Complex.natCast_re];positivity
  have N:(n:ℂ)+b≠0:=by intro h;rw[h] at X;exact lt_irrefl _ X
  have V:(-2*((n:ℂ)+b)).re<0:=by rw[neg_mul,Complex.neg_re,show (2*((n:ℂ)+b)).re=2*(((n:ℂ)+b).re) by rw[two_mul,Complex.add_re,two_mul]];linarith
  refine ⟨(integrableOn_exp_mul_complex_Ioi V 0).const_mul (2:ℂ),?_⟩
  change (∫t in Ioi (0:ℝ),(2:ℂ)*Complex.exp ((-2*((n:ℂ)+b))*(t:ℂ)))=_
  rw[integral_const_mul,integral_exp_mul_complex_Ioi V 0];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero];field_simp[N] <;> ring
lemma bfModePair_integral {b:ℂ}(B:0<b.re)(n:ℕ):
    IntegrableOn (bfModePair b n) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),bfModePair b n t)=bfPoleTerm b n:=by
  have H:=bfLap_integral B n;have J:=bfLap_integral (b:=1) (by norm_num) n
  exact ⟨H.1.sub J.1,by unfold bfModePair bfPoleTerm;rw[integral_sub H.1 J.1,H.2,J.2]⟩
lemma bfLap_split (b:ℂ)(n:ℕ)(t:ℝ):
    bfLap b n t=(Real.exp (-(2*t)):ℂ)^n*(2*Complex.exp (-b*(2*(t:ℂ)))):=by
  have E:(-2*((n:ℂ)+b))*(t:ℂ)=(n:ℂ)*(-(2*(t:ℂ)))+ -b*(2*(t:ℂ)):=by ring
  have X:(Real.exp (-(2*t)):ℂ)=Complex.exp (-(2*(t:ℂ))):=by push_cast;rfl
  rw[bfLap,E,Complex.exp_add,Complex.exp_natCast_mul,X];ring
lemma bfMode_cut (b:ℂ)(N:ℕ){t:ℝ}(T:0<t):
    (∑j∈Finset.range N,bfModePair b j t)=(1-Real.exp (-(2*t))^N) • bfHalfTime b t:=by
  let q:=Real.exp (-(2*t))
  have Q:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have D:1-(q:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr Q).ne'
  have E:Complex.exp (-(1:ℂ)*(2*(t:ℂ)))=(q:ℂ):=by unfold q;rw[neg_one_mul,Complex.ofReal_exp];push_cast;rfl
  have Eq(j:ℕ):bfModePair b j t=(q:ℂ)^j*(2*(Complex.exp (-b*(2*(t:ℂ)))-(q:ℂ))):=by rw[bfModePair,bfLap_split,bfLap_split,E];change (q:ℂ)^j*_- (q:ℂ)^j*_= _;ring
  simp_rw[Eq];rw[←Finset.sum_mul,show (∑j∈Finset.range N,(q:ℂ)^j)=(1-(q:ℂ)^N)/(1-(q:ℂ)) from (eq_div_iff D).mpr (geom_sum_mul_neg _ _)]
  unfold bfHalfTime;rw[Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow];change _=(1-(q:ℂ)^N)*(2*(_-(q:ℂ))/(1-(q:ℂ)));ring
theorem bf_partial_fraction_limit {b:ℂ}(B:0<b.re):
    Tendsto (fun N:ℕ=>∑j∈Finset.range N,bfPoleTerm b j) atTop (𝓝 (Complex.digamma 1-Complex.digamma b)):=by
  let S:=fun (N:ℕ)(t:ℝ)=>∑j∈Finset.range N,bfModePair b j t
  have J(N:ℕ):IntegrableOn (S N) (Ioi 0):=integrable_finsetSum _ (fun j _=>(bfModePair_integral B j).1)
  have H:=bf_time_chart_transfer B
  have T:Tendsto (fun N:ℕ=>∫t in Ioi (0:ℝ),S N t) atTop (𝓝 (∫t in Ioi (0:ℝ),bfHalfTime b t)):=by
    refine tendsto_integral_filter_of_dominated_convergence (F:=S) (fun t=>‖bfHalfTime b t‖) ?_ ?_ H.1.norm ?_
    · exact Eventually.of_forall fun N=>(J N).aestronglyMeasurable
    · apply Eventually.of_forall;intro N;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t T
      have P:Real.exp (-(2*t))<1:=Real.exp_lt_one_iff.mpr (by linarith [show 0<t from T])
      have A:=pow_le_one₀ (Real.exp_pos (-(2*t))).le P.le (n:=N)
      rw[show S N t=_ from bfMode_cut b N T,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr A)]
      apply mul_le_of_le_one_left (norm_nonneg _);linarith [pow_nonneg (Real.exp_pos (-(2*t))).le N]
    · filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t T
      have P:Real.exp (-(2*t))<1:=Real.exp_lt_one_iff.mpr (by linarith [show 0<t from T])
      have H:=(tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(2*t))).le P).const_sub (1:ℝ)
      simpa only[sub_zero,one_smul] using (H.smul_const (bfHalfTime b t)).congr (fun n=>(bfMode_cut b n T).symm)
  rw[H.2] at T;apply T.congr;intro N;unfold S;rw[integral_finsetSum _ (fun j _=>(bfModePair_integral B j).1)]
  exact Finset.sum_congr rfl fun j _=>(bfModePair_integral B j).2
#print axioms bf_partial_fraction_limit
end
end AdS4CFT3.Scalar.Thermal
