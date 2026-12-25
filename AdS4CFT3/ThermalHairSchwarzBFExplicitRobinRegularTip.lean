import AdS4CFT3.ThermalHairSchwarzBFExplicitRobinGrowth
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The explicit growing BF wave is genuinely future-horizon regular

The stationary amplitude vanishes like exp(τ) at r=1, but its future
advanced scalar amplitude is nonzero. The potentially singular
log(r)/(r-1) is precisely the analytic desingularized slope of log at 1;
its value and derivative are finite. This checks genuine horizon
regularity instead of declaring a decaying stationary amplitude
ingoing without controlling its derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
open Real Set Filter
open scoped Topology

def phase (r : ℝ):=(r-1)/root r
def advanced (r : ℝ):=2*dslope Real.log 1 r*exp (-log r/2)

theorem phase_jet {r : ℝ} (h : 1<r) : HasDerivAt phase (phase r/f r) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have q:root r^2=f r:=sq_sqrt fp.le
  apply (((hasDerivAt_id' r).sub_const 1).fun_div (root_jet h) tp.ne').congr_deriv
  dsimp [phase];rw [←q]
  field_simp [tp.ne'];rw [q];dsimp [f];ring

theorem advance_is_analytic {r : ℝ} (rp : 0<r) : AnalyticAt ℝ advanced r:=by
  have L:=analyticAt_log rp
  have A:=L.dslope 1
  have B:AnalyticAt ℝ (fun t : ℝ=>exp (-log t/2)) r:=((L.neg).div_const (c:=2)).rexp'
  unfold advanced
  exact (analyticAt_const.mul A).mul B

theorem advance_tip_value : advanced 1=2:=by
  rw [advanced,dslope_same, (Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)).deriv]
  norm_num

theorem adv_original {r : ℝ} (h : 1<r) : advanced r=2*log r/((r-1)*sqrt r):=by
  have p:0<r:=by linarith
  have t:0<sqrt r:=sqrt_pos.mpr p
  have e:exp (-log r/2)=(sqrt r)⁻¹:=by
    rw [show -log r/2=-(log r/2) by ring,exp_neg]
    congr 1
    have e:2*log (sqrt r)=log r:=by
      have z:=Real.log_pow (sqrt r) 2
      rw [Real.sq_sqrt p.le] at z
      norm_num at z
      exact z.symm
    rw [show log r/2=log (sqrt r) by linarith,Real.exp_log t]
  rw [advanced,dslope_of_ne _ h.ne',slope_def_field,log_one,sub_zero,e]
  field_simp [t.ne',sub_ne_zero.mpr h.ne'] <;> ring

theorem physical_ingoing_factor {r : ℝ} (h : 1<r) : scalar r=phase r*advanced r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  rw [adv_original h];dsimp [phase,scalar]
  field_simp [tp.ne',(sqrt_pos.mpr rp).ne',sub_ne_zero.mpr h.ne'] <;> ring

theorem phase_positive {r : ℝ} (h : 1<r):0<phase r:=div_pos (sub_pos.mpr h) (background_pos h).2.2

theorem genuine_tip_limits :
    Tendsto advanced (𝓝[>](1:ℝ)) (𝓝 2) ∧
    Tendsto (deriv advanced) (𝓝[>](1:ℝ)) (𝓝 (deriv advanced 1)):=by
  have J:=advance_is_analytic (r:=1) (by norm_num)
  constructor
  · rw [←advance_tip_value]
    exact J.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact J.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_horizon_jets {r : ℝ} (h : 1<r) :
    HasDerivAt scalar (phase r/f r*advanced r+phase r*deriv advanced r) r :=by
  have a:0<r:=by linarith
  have j:=((phase_jet h).fun_mul (advance_is_analytic a).differentiableAt.hasDerivAt)
  apply j.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t ht
  exact physical_ingoing_factor ht

#print axioms physical_ingoing_factor
#print axioms genuine_tip_limits
#print axioms actual_horizon_jets
end AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
