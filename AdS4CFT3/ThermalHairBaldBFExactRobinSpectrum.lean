import AdS4CFT3.ThermalHairBaldBFSeriesBoundaryMaster
import AdS4CFT3.ThermalHairBaldBFSeriesHorizonMaster
import AdS4CFT3.ThermalHairBaldBFRobinCoefficientContinuity
import AdS4CFT3.ThermalHairBaldBFRobinUnboundedRange
import AdS4CFT3.ThermalHairSchwarzBFRealPhysicalEndpoints
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Robin threshold for the unit-radius BF scalar branch

For every physical compact hyperbolic eigenvalue λ>0 (including
λ>1/4 with complex conjugate Gauss parameters) the real scalar
growth response is a strictly decreasing continuous function of
z≥0, with unbounded lower range. It equals its static threshold
at zero. Thus below that threshold every real Robin coefficient
has exactly one positive real exponent on the regular normalized
scalar branch; at and above the threshold none. The angular
eigenvalue and the choice of quantization are explicit inputs.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem α_positive {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):0<α lam z:=by
  have P:=physical_params lp zp
  exact mul_pos (by norm_num) (logCoefficient_positive P.1 P.2)

theorem ratio_matches_physical {lam z : ℝ} (lp : 0<lam) (zp : 0≤z) (μ : ℝ):
    β lam z μ/α lam z=couplingRatio lam μ z:=by
  have n:2*growthK lam z≠0:=(α_positive lp zp).ne'
  change (growthB lam z+(2*growthK lam z)*log μ)/(2*growthK lam z)=growthB lam z/(2*growthK lam z)+log μ
  rw [add_div, mul_div_cancel_left₀ _ n]

theorem every_horizon_wronskian_zero {lam z t : ℝ} (lp : 0<lam) (zp : 0≤z) (zt : z<t):
    Tendsto (RealWeyl.wronskian (field lam z) (momentum lam z) (field lam t) (momentum lam t))
      (𝓝[>](1:ℝ)) (𝓝 0):=by
  unfold RealWeyl.wronskian
  have b:=growth_master_tip lp (zp.trans_lt zt)
  rcases eq_or_lt_of_le zp with h|h
  · subst z
    have a:=static_master_tip lp
    simpa [RealWeyl.wronskian] using (a.1.mul b.2).sub (a.2.mul b.1)
  · have a:=growth_master_tip lp h
    simpa [RealWeyl.wronskian] using (a.1.mul b.2).sub (a.2.mul b.1)

theorem ratio_strictly_descending {lam μ : ℝ} (lp : 0<lam) (mp : 0<μ):
    StrictAntiOn (couplingRatio lam μ) (Ici 0):=by
  intro z zp t tp zt
  rw [←ratio_matches_physical lp zp μ,←ratio_matches_physical lp tp μ]
  exact RealWeyl.strict_robin_order (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<3*1^2)
    zp zt (actual_scalar_mode lp zp) (actual_scalar_mode lp tp)
    (fun r h=>(actual_branch_positive lp zp r h).1) (fun r h=>(actual_branch_positive lp tp r h).1)
    (α_positive lp zp) (α_positive lp tp) (RealWeyl.physical_log_limit mp)
    (physical_BF_trace lp zp mp) (physical_BF_trace lp tp mp) (every_horizon_wronskian_zero lp zp zt)

theorem one_positive_robin_growth_iff {lam μ κ : ℝ} (lp : 0<lam) (mp : 0<μ):
    (∃! z : ℝ,0<z ∧ κ*α lam z=β lam z μ) ↔ κ<couplingRatio lam μ 0:=by
  have mono : StrictAntiOn (couplingRatio lam μ) (Ici 0):=ratio_strictly_descending lp mp
  have eq(z : ℝ)(zp : 0≤z):κ*α lam z=β lam z μ ↔ couplingRatio lam μ z=κ:=by
    rw [←ratio_matches_physical lp zp μ,div_eq_iff (α_positive lp zp).ne'];constructor <;> intro e <;> linarith
  constructor
  · rintro ⟨z,⟨zp,h⟩,_⟩
    rw [←(eq z zp.le).mp h]
    exact mono (show (0:ℝ)∈Ici 0 by simp) zp.le zp
  · intro h
    have atBot:Tendsto (couplingRatio lam μ) atTop atBot:=robin_ratio_tends_atBot lp μ
    obtain ⟨t,tp,k⟩:=((eventually_gt_atTop (0:ℝ)).and (atBot.eventually (eventually_lt_atBot κ))).exists
    have cont:ContinuousOn (couplingRatio lam μ) (Icc 0 t):=
      (coupling_continuousOn lam μ lp).mono Icc_subset_Ici_self
    obtain ⟨z,zp',e⟩:=intermediate_value_Icc' tp.le cont ⟨k.le,h.le⟩
    have pos:0<z:=by
      by_contra! zz
      have E:z=0:=le_antisymm zz zp'.1
      subst z;exact h.ne e.symm
    refine ⟨z,⟨pos,(eq z pos.le).mpr e⟩,?_⟩
    intro w hw
    exact mono.injOn hw.1.le pos.le ((eq w hw.1.le).mp hw.2 |>.trans e.symm)

#print axioms ratio_strictly_descending
#print axioms one_positive_robin_growth_iff
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
