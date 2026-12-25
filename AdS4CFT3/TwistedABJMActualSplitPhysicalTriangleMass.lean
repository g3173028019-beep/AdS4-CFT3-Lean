import AdS4CFT3.TwistedABJMActualSplitPhysicalTriangleMixture
import AdS4CFT3.TwistedABJMActualSplitPhysicalKernelMass
/-! # The sharp triangular mixture recovers the exact true split cubic mass

The finite second moment of the genuine positive phase slope
weight equals the finite short-kernel half-mass times two minus
explicit endpoint tails. Both endpoint terms vanish exponentially.
Thus the triangular cell lower bound uses the exact independently
derived physical Bernoulli coefficient, not a lower surrogate mass.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory Filter intervalIntegral
open AdS4CFT3.Twisted
variable {a b α:ℝ}

theorem actual_split_physical_triangle_mass_finite(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){H:ℝ}(H0:0≤H):
    (∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h)=
      2*(∫h in (0:ℝ)..H,actualSplitPhysicalTail a b α h)-
        2*H*actualSplitPhysicalTail a b α H-H^2*actualSplitPhysicalDefect a b α H:=by
  let g:=actualSplitPhysicalDefect a b α
  let w:=actualSplitPhysicalSlopeWeight a b α
  let T(t:ℝ):ℝ:=actualSplitPhysicalTail a b α 0-(∫u in (0:ℝ)..t,g u)
  have Cg:Continuous g:=actual_split_physical_defect_cont P A
  have Cw:Continuous w:=actual_split_physical_slope_weight_cont P A
  have TD(t:ℝ):HasDerivAt T (-g t) t:=by
    exact (intervalIntegral.integral_hasDerivAt_right (Cg.intervalIntegrable 0 t)
      Cg.aestronglyMeasurable.stronglyMeasurableAtFilter Cg.continuousAt).const_sub _
  have CT:Continuous T:=continuous_iff_continuousAt.mpr fun t=>(TD t).continuousAt
  have TT(t:ℝ)(t0:0≤t):T t=actualSplitPhysicalTail a b α t:=by
    unfold T
    rw [←actual_split_physical_tail_difference P A le_rfl t0]
    ring
  have D1(t:ℝ):HasDerivAt (fun u=>u*T u) (T t-t*g t) t:=by
    convert (hasDerivAt_id' t).mul (TD t) using 1 <;>ring
  have D2(t:ℝ):HasDerivAt (fun u=>u^2*g u) (2*t*g t-t^2*w t) t:=by
    convert ((hasDerivAt_id' t).pow 2).mul (actual_split_physical_defect_deriv P A t) using 1 <;> simp only [Pi.pow_apply,g,w] <;>ring
  have I1:IntervalIntegrable (fun t=>t*g t) volume 0 H:=
    (continuous_id.mul Cg).intervalIntegrable _ _
  have I2:IntervalIntegrable (fun t=>2*t*g t) volume 0 H:=
    ((continuous_const.mul continuous_id).mul Cg).intervalIntegrable _ _
  have I3:IntervalIntegrable (fun t=>t^2*w t) volume 0 H:=
    ((continuous_id.pow 2).mul Cw).intervalIntegrable _ _
  have J1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D1 t)
    ((CT.intervalIntegrable 0 H).sub I1)
  have J2:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D2 t) (I2.sub I3)
  rw [intervalIntegral.integral_sub (CT.intervalIntegrable _ _) I1,TT H H0,zero_mul,sub_zero] at J1
  rw [intervalIntegral.integral_sub I2 I3,zero_pow (by decide:2≠0),zero_mul,sub_zero] at J2
  have Z:(∫t in (0:ℝ)..H,2*t*g t)=2*(∫t in (0:ℝ)..H,t*g t):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro t _;ring
  rw [Z] at J2
  have I:(∫t in (0:ℝ)..H,T t)=∫t in (0:ℝ)..H,actualSplitPhysicalTail a b α t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le H0] at ht
    exact TT t ht.1
  rw [I] at J1
  change _=_ at J1
  change (∫h in (0:ℝ)..H,h^2*w h)=_
  linarith

theorem actual_split_physical_tail_integrable(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    IntegrableOn (actualSplitPhysicalTail a b α) (Ioi 0):=by
  let T(t:ℝ):ℝ:=actualSplitPhysicalTail a b α 0-(∫u in (0:ℝ)..t,actualSplitPhysicalDefect a b α u)
  have CT:Continuous T:=continuous_const.sub
    (intervalIntegral.continuous_primitive (fun u v=>(actual_split_physical_defect_cont P A).intervalIntegrable u v) 0)
  have E:actualSplitPhysicalTail a b α=ᵐ[volume.restrict (Ioi (0:ℝ))] T:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t t0
    unfold T
    rw [←actual_split_physical_tail_difference P A le_rfl t0.le]
    ring
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 8).mono'
    (CT.aestronglyMeasurable.congr E.symm)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t t0
  rw [Real.norm_of_nonneg (actual_split_physical_tail_nonneg P A t)]
  exact actual_split_physical_tail_exp P A t0.le

theorem actual_split_physical_triangle_mass_limit(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    Tendsto (fun H=>∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h) atTop
      (𝓝 (bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))) :=by
  have I:=intervalIntegral_tendsto_integral_Ioi 0 (actual_split_physical_tail_integrable P A) tendsto_id
  have C:Tendsto (fun H:ℝ=>2*H*actualSplitPhysicalTail a b α H) atTop (𝓝 0):=by
    apply squeeze_zero' _ _
      (show Tendsto (fun H:ℝ=>16*(H^1*Real.exp (-H))) atTop (𝓝 0) from by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 16)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t t0
      exact mul_nonneg (by positivity) (actual_split_physical_tail_nonneg P A _)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t t0
      have F:=mul_le_mul_of_nonneg_left (actual_split_physical_tail_exp P A t0) (show 0≤2*t by positivity)
      simpa only [pow_one] using (show 2*t*actualSplitPhysicalTail a b α t≤16*(t*Real.exp (-t)) by linarith)
  have D:Tendsto (fun H:ℝ=>H^2*actualSplitPhysicalDefect a b α H) atTop (𝓝 0):=by
    apply squeeze_zero' _ _
      (show Tendsto (fun H:ℝ=>8*(H^2*Real.exp (-H))) atTop (𝓝 0) from by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 8)
    · exact Eventually.of_forall fun t=>mul_nonneg (sq_nonneg _) (actual_split_physical_defect_pos P A _).le
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t t0
      have F:=mul_le_mul_of_nonneg_left (actual_split_physical_defect_exp P A t0) (sq_nonneg t)
      convert F using 1 <;>ring
  have E:=((I.const_mul 2).sub C).sub D
  have M:=actual_split_physical_kernel_mass a b α P A
  unfold actualSplitPhysicalKernel at M
  rw [integral_comp_abs] at M
  rw [←M]
  apply Tendsto.congr' _ (by simpa only [sub_zero] using E)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with H H0
  exact (actual_split_physical_triangle_mass_finite P A H0).symm

#print axioms actual_split_physical_triangle_mass_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
