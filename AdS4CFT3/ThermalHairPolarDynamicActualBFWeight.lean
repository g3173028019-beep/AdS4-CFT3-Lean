import AdS4CFT3.ThermalHairPolarDynamicUVPhaseLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The physical AdS BF weight and arbitrary positive renormalization scale

The source-free UV lemma applies at exactly the physical r^(3/2)
weight and log(r/μ), not a formal scaling family. In particular
the log scale shift does not change the vanishing Dirichlet source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Real Filter
open scoped Topology

def dynBFLog (μ r:ℝ):ℂ:=Real.log (r/μ)
def dynBFWeight (r:ℝ):ℂ:=(r:ℂ)*(Real.sqrt r:ℂ)

theorem actual_BF_boundary_weight {μ:ℝ} (mp:0<μ):
    BoundaryWeight (dynBFLog μ) dynBFWeight:=by
  have l:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have W:Tendsto (fun r:ℝ=>Real.sqrt r) atTop atTop:=Real.tendsto_sqrt_atTop
  constructor
  · constructor
    · exact (l.eventually (eventually_ne_atTop 0)).mono (fun r h=>Complex.ofReal_ne_zero.mpr h)
    · simpa [dynBFLog,Function.comp_def,Complex.ofReal_inv] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp l)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
      have e:(r*Real.sqrt r)^2=r^3:=by rw [mul_pow,Real.sq_sqrt rp.le];ring
      simpa only [dynBFWeight,Complex.ofReal_pow,Complex.ofReal_mul] using congrArg (fun x:ℝ=>(x:ℂ)) e
  · filter_upwards with r
    dsimp [dynBFWeight];rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  · have H:Tendsto (fun r:ℝ=>(Real.sqrt r:ℂ)⁻¹) atTop (𝓝 0):=by
      simpa [Function.comp_def,Complex.ofReal_inv] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp W)
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    dsimp [dynBFWeight]
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr rp).ne']

theorem dynBFWeight_rpow (r:ℝ) (rp:0≤r):
    dynBFWeight r=(r^(3/2:ℝ):ℝ):=by
  rcases rp.eq_or_lt with h|h
  · subst r;norm_num [dynBFWeight,Real.zero_rpow]
  have e:r*Real.sqrt r=r^(3/2:ℝ):=by
    rw [Real.sqrt_eq_rpow]
    calc
      r*r^(1/2:ℝ)=r^(1:ℝ)*r^(1/2:ℝ):=by rw [Real.rpow_one]
      _=r^(1+1/2:ℝ):=(Real.rpow_add h _ _).symm
      _=r^(3/2:ℝ):=by norm_num
  simpa only [dynBFWeight,Complex.ofReal_mul] using congrArg (fun x:ℝ=>(x:ℂ)) e

#print axioms actual_BF_boundary_weight
#print axioms dynBFWeight_rpow
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
