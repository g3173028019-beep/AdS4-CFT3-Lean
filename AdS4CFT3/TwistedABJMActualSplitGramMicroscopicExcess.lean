import AdS4CFT3.TwistedABJMActualSplitUniformStrictSlope
import AdS4CFT3.TwistedABJMActualSplitPhysicalCellLiminf
/-! # Microscopic overlap variance retained in the true split triangle mixture

The finite cell lower bound came from a Cauchy-Schwarz window count.
Its excess is an actual nonnegative two-particle quantity, measuring
deviation from constant microscopic window density. A strictly split
combined slope lower bound controls the integral of *all* such
excesses over any bounded microscopic window, without root spacing.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory intervalIntegral
variable {a b α:ℝ}

def actualSplitCellOverlap{I:Type*}(J:Finset I)(x:I→ℝ)(h:ℝ):ℝ:=
  ∑i∈J,∑j∈J,max (h-|x i-x j|) 0

def actualSplitCellOverlapExcess{I:Type*}(J:Finset I)(x:I→ℝ)(L h:ℝ):ℝ:=
  actualSplitCellOverlap J x h-(J.card:ℝ)^2*h^2/(L+h)

theorem actual_split_cell_overlap_excess_nonneg{I:Type*}(J:Finset I)(x:I→ℝ)
    {l u h:ℝ}(LU:l<u)(h0:0≤h)(X:∀i∈J,x i∈Set.Icc l u):
    0≤actualSplitCellOverlapExcess J x (u-l) h:=by
  rcases eq_or_lt_of_le h0 with Z|Z
  · rw [←Z]
    simp [actualSplitCellOverlapExcess,actualSplitCellOverlap,abs_nonneg,max_eq_right]
  · have K:=actual_triangle_cell_lower J x LU.le Z X
    unfold actualSplitCellOverlapExcess actualSplitCellOverlap
    apply sub_nonneg.mpr
    convert K using 1
    · ring
    · rfl

theorem actual_split_cell_overlap_excess_continuousOn{I:Type*}(J:Finset I)(x:I→ℝ)
    {L:ℝ}(L0:0<L):ContinuousOn (actualSplitCellOverlapExcess J x L) (Set.Ici 0):=by
  unfold actualSplitCellOverlapExcess actualSplitCellOverlap
  refine (continuous_finsetSum _ (fun i _=>continuous_finsetSum _
    (fun j _=>(continuous_id.sub continuous_const).max continuous_const))).continuousOn.sub ?_
  apply ContinuousOn.div ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
    (continuous_const.add continuous_id).continuousOn
  intro u hu
  change L+u≠0
  exact ne_of_gt (by linarith [show 0≤u from hu])

theorem actual_split_cell_overlap_excess_integrable{I:Type*}(J:Finset I)(x:I→ℝ)
    {L T:ℝ}(L0:0<L)(T0:0≤T):IntervalIntegrable (actualSplitCellOverlapExcess J x L) volume 0 T:=by
  apply ContinuousOn.intervalIntegrable
  refine (actual_split_cell_overlap_excess_continuousOn J x L0).mono ?_
  rw [Set.uIcc_of_le T0]
  exact Set.Icc_subset_Ici_self

theorem actual_split_physical_cell_triangle_excess{I:Type*}(J:Finset I)(x:I→ℝ)
    (P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    (AS:a<Real.pi/2)(BS:b<Real.pi/2){l u R T:ℝ}(LU:l<u)(R0:0≤R)(RT:R≤T)
    (X:∀i∈J,x i∈Set.Icc l u):
    actualSplitUniformSlopeFloor a b*Real.exp (-R)*
      (∫h in (0:ℝ)..R,actualSplitCellOverlapExcess J x (u-l) h)+
      (J.card:ℝ)^2*(∫h in (0:ℝ)..T,h^2/(u-l+h)*actualSplitPhysicalSlopeWeight a b α h)≤
      ∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j):=by
  let w:=actualSplitPhysicalSlopeWeight a b α
  let f:=actualSplitCellOverlapExcess J x (u-l)
  let c:=actualSplitUniformSlopeFloor a b*Real.exp (-R)
  have T0:0≤T:=R0.trans RT
  have Q:=actual_split_uniform_slope_floor_pos P AS BS
  have C:=actual_split_physical_slope_weight_cont P A
  have F:=actual_split_cell_overlap_excess_continuousOn J x (sub_pos.mpr LU)
  have F0(h:ℝ)(h0:0≤h):0≤f h:=actual_split_cell_overlap_excess_nonneg J x LU h0 X
  have Int(s t:ℝ)(s0:0≤s)(t0:0≤t):IntervalIntegrable (fun h=>f h*w h) volume s t:=by
    apply ContinuousOn.intervalIntegrable
    apply (F.mul C.continuousOn).mono
    intro h hh
    rcases Set.mem_uIcc.mp hh with H|H
    · exact s0.trans H.1
    · exact t0.trans H.1
  have I0:=actual_split_cell_overlap_excess_integrable J x (sub_pos.mpr LU) R0
  have B:c*(∫h in (0:ℝ)..R,f h)≤∫h in (0:ℝ)..R,f h*w h:=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on R0 (I0.const_mul _) (Int 0 R le_rfl R0)
    intro h hh
    have Z:=actual_split_uniform_slope_exp_floor P AS BS A h
    rw [abs_of_nonneg hh.1] at Z
    have W:c≤w h:=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hh.2]:-R≤ -h)) Q.le).trans Z
    nlinarith only [mul_le_mul_of_nonneg_right W (F0 h hh.1)]
  have Non:0≤∫h in R..T,f h*w h:=by
    apply intervalIntegral.integral_nonneg RT
    intro h hh
    exact mul_nonneg (F0 h (R0.trans hh.1)) (actual_split_physical_slope_weight_pos P A h).le
  have Split:=intervalIntegral.integral_add_adjacent_intervals (Int 0 R le_rfl R0) (Int R T R0 T0)
  have D:IntervalIntegrable (fun h=>h^2/(u-l+h)*w h) volume 0 T:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ C.continuousOn
    apply ContinuousOn.div (continuous_id.pow 2).continuousOn (continuous_const.add continuous_id).continuousOn
    intro h hh
    rw [Set.uIcc_of_le T0] at hh
    change u-l+h≠0
    exact ne_of_gt (by linarith [hh.1])
  have Eq(h:ℝ):f h*w h+(J.card:ℝ)^2*(h^2/(u-l+h)*w h)=
      ∑i∈J,∑j∈J,max (h-|x i-x j|) 0*w h:=by
    unfold f actualSplitCellOverlapExcess actualSplitCellOverlap
    simp only [←Finset.sum_mul]
    ring
  have E:=intervalIntegral.integral_add (Int 0 T le_rfl T0) (D.const_mul ((J.card:ℝ)^2))
  rw [intervalIntegral.integral_const_mul] at E
  have Ek:(∫h in (0:ℝ)..T,∑i∈J,∑j∈J,max (h-|x i-x j|) 0*w h)≤
      ∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j):=by
    have Fc(i j:I):Continuous (fun h=>max (h-|x i-x j|) 0*w h):=
      ((continuous_id.sub continuous_const).max continuous_const).mul C
    rw [intervalIntegral.integral_finsetSum (fun i _=>(continuous_finsetSum _
      (fun j _=>Fc i j)).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(Fc _ j).intervalIntegrable _ _)]
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
      actual_split_physical_triangle_kernel_lower P A _ T0
  simp_rw [Eq] at E
  linarith only [B,Non,Split,E,Ek]

#print axioms actual_split_physical_cell_triangle_excess
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
