import AdS4CFT3.TwistedABJMActualSplitPhysicalShortTail
import AdS4CFT3.TwistedABJMPhysicalTriangleCellBound
/-! # Positive finite truncated triangular mixture of the true split kernel

The physical occupancy has derivative equal to minus the
imaginary actual natural log slope divided by 2π, strictly
positive on the full natural chamber. Integrating a genuine
derivative gives the exact finite-cutoff triangular mixture
with nonnegative remainder. It then bounds each physical
cell energy by the positive weighted overlap lower bound.
This is the continuum local-kernel liminf mechanism without
any actual lattice or spacing assumption.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory intervalIntegral Complex Finset
variable {a b α:ℝ}

def actualSplitPhysicalSlopeWeight(a b α t:ℝ):ℝ:=
  -(actualSplitNaturalSlope a b (actualFixedAngleLogPoint α t)).im/(2*Real.pi)

theorem actual_split_physical_slope_weight_pos(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    0<actualSplitPhysicalSlopeWeight a b α t:=by
  unfold actualSplitPhysicalSlopeWeight
  exact div_pos (actual_split_natural_slope_strict_dissipation a b P _
    ((actual_split_allowed_angle_strip a b t α).mpr A)) (by positivity)

theorem actual_split_physical_defect_deriv(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    HasDerivAt (actualSplitPhysicalDefect a b α) (-actualSplitPhysicalSlopeWeight a b α t) t:=by
  let s:=actualFixedAngleLogPoint α t
  let g:=actualSplitNaturalSlope a b s
  have H:=actual_split_natural_log_deriv a b P s ((actual_split_allowed_angle_strip a b t α).mpr A)
  have D:HasDerivAt (fun z:ℂ=>actualSplitNaturalLogEdge a b (z+(α:ℂ)*I)) g (t:ℂ):=by
    simpa [s,g,actualFixedAngleLogPoint,Function.comp_def,mul_one] using H.comp (t:ℂ)
      ((hasDerivAt_id' (t:ℂ)).add_const ((α:ℂ)*I))
  have E:HasDerivAt (fun u:ℝ=>(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)).im) g.im t:=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t D.comp_ofReal
  exact (E.neg.div_const (2*Real.pi)).const_sub 1

theorem actual_split_physical_slope_weight_cont(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):Continuous (actualSplitPhysicalSlopeWeight a b α):=by
  rw [continuous_iff_continuousAt]
  intro t
  let s:=actualFixedAngleLogPoint α
  have S:ContinuousAt s t:=by unfold s actualFixedAngleLogPoint;fun_prop
  have V:=actual_split_natural_factor_nonzero a b P (s t)
    ((actual_split_allowed_angle_strip a b t α).mpr A)
  have H:ContinuousAt (fun u=>Complex.cosh (s u)/(Complex.sinh (s u)+I*(Real.sin b:ℂ))) t:=
    (Complex.continuous_cosh.continuousAt.comp S).div
      ((Complex.continuous_sinh.continuousAt.comp S).add continuousAt_const) V.1
  have J:ContinuousAt (fun u=>Complex.cosh (s u)/(Complex.sinh (s u)-I*(Real.sin a:ℂ))) t:=
    (Complex.continuous_cosh.continuousAt.comp S).div
      ((Complex.continuous_sinh.continuousAt.comp S).sub continuousAt_const) V.2
  exact ((Complex.continuous_im.continuousAt.comp (H.sub J)).neg).div_const _

theorem actual_split_physical_triangle_partial(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){r H:ℝ}(r0:0≤r)(RH:r≤H):
    (∫u in r..H,(u-r)*actualSplitPhysicalSlopeWeight a b α u)=
      actualSplitPhysicalTail a b α r-actualSplitPhysicalTail a b α H-
        (H-r)*actualSplitPhysicalDefect a b α H:=by
  let g:=actualSplitPhysicalDefect a b α
  let w:=actualSplitPhysicalSlopeWeight a b α
  have Cg:=actual_split_physical_defect_cont P A
  have Cw:=actual_split_physical_slope_weight_cont P A
  have F(t:ℝ):HasDerivAt (fun u=>(u-r)*g u) (g t-(t-r)*w t) t:=by
    convert ((hasDerivAt_id' t).sub_const r).mul (actual_split_physical_defect_deriv P A t) using 1 <;> ring
  have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>F u)
    ((Cg.sub ((continuous_id.sub continuous_const).mul Cw)).intervalIntegrable r H)
  have Gint:IntervalIntegrable g volume r H:=Cg.intervalIntegrable _ _
  have Wint:IntervalIntegrable (fun u=>(u-r)*w u) volume r H:=((continuous_id.sub continuous_const).mul Cw).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub Gint Wint] at D
  rw [←actual_split_physical_tail_difference P A r0 RH] at D
  simp only [sub_self,zero_mul,sub_zero] at D
  change (∫u in r..H,(u-r)*w u)=_
  linarith

theorem actual_split_physical_triangle_kernel_lower(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ){H:ℝ}(H0:0≤H):
    (∫u in (0:ℝ)..H,max (u-|t|) 0*actualSplitPhysicalSlopeWeight a b α u)≤
      actualSplitPhysicalKernel a b α t:=by
  let r:=|t|
  let w:=actualSplitPhysicalSlopeWeight a b α
  have r0:0≤r:=abs_nonneg _
  have Cw:=actual_split_physical_slope_weight_cont P A
  change (∫u in (0:ℝ)..H,max (u-r) 0*w u)≤actualSplitPhysicalTail a b α r
  by_cases RH:r≤H
  · have F:(∫u in (0:ℝ)..r,max (u-r) 0*w u)=0:=by
      rw [intervalIntegral.integral_of_le r0]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      rw [max_eq_right (sub_nonpos.mpr hu.2),zero_mul]
    have G:(∫u in r..H,max (u-r) 0*w u)=∫u in r..H,(u-r)*w u:=by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le RH] at hu
      change max (u-r) 0*w u=(u-r)*w u
      rw [max_eq_left (sub_nonneg.mpr hu.1)]
    have C:Continuous (fun u:ℝ=>max (u-r) 0*w u):=((continuous_id.sub continuous_const).max continuous_const).mul Cw
    rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 r) (C.intervalIntegrable r H),F,zero_add,G,
      actual_split_physical_triangle_partial P A r0 RH]
    linarith [actual_split_physical_tail_nonneg P A H,
      mul_nonneg (sub_nonneg.mpr RH) (actual_split_physical_defect_pos P A H).le]
  · have F:(∫u in (0:ℝ)..H,max (u-r) 0*w u)=0:=by
      rw [intervalIntegral.integral_of_le H0]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      rw [max_eq_right (sub_nonpos.mpr (hu.2.trans (le_of_not_ge RH))),zero_mul]
    rw [F]
    exact actual_split_physical_tail_nonneg P A r

theorem actual_split_physical_cell_lower {I:Type*}(J:Finset I)(x:I→ℝ)
    (P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    {l u H:ℝ}(LU:l<u)(H0:0≤H)(X:∀i∈J,x i∈Set.Icc l u):
    (J.card:ℝ)^2*(∫h in (0:ℝ)..H,h^2/(u-l+h)*actualSplitPhysicalSlopeWeight a b α h)≤
      ∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j):=by
  let w:=actualSplitPhysicalSlopeWeight a b α
  have C:=actual_split_physical_slope_weight_cont P A
  have F(i j:I):IntervalIntegrable (fun h=>max (h-|x i-x j|) 0*w h) volume 0 H:=
    (((continuous_id.sub continuous_const).max continuous_const).mul C).intervalIntegrable _ _
  have FC(i j:I):Continuous (fun h=>max (h-|x i-x j|) 0*w h):=
    ((continuous_id.sub continuous_const).max continuous_const).mul C
  have GC(i:I):Continuous (fun h=>∑j∈J,max (h-|x i-x j|) 0*w h):=
    continuous_finsetSum _ (fun j _=>FC i j)
  have G(i:I):IntervalIntegrable (fun h=>∑j∈J,max (h-|x i-x j|) 0*w h) volume 0 H:=
    (GC i).intervalIntegrable _ _
  have GI:IntervalIntegrable (fun h=>∑i∈J,∑j∈J,max (h-|x i-x j|) 0*w h) volume 0 H:=
    (continuous_finsetSum _ (fun i _=>GC i)).intervalIntegrable _ _
  have D:IntervalIntegrable (fun h=>h^2/(u-l+h)*w h) volume 0 H:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ C.continuousOn
    apply ContinuousOn.div (continuous_id.pow 2).continuousOn (continuous_const.add continuous_id).continuousOn
    intro h hh
    rw [Set.uIcc_of_le H0] at hh
    change u-l+h≠0
    exact ne_of_gt (by linarith [hh.1])
  calc
    _=(∫h in (0:ℝ)..H,(J.card:ℝ)^2*(h^2/(u-l+h)*w h)):=by rw [intervalIntegral.integral_const_mul]
    _≤∫h in (0:ℝ)..H,∑i∈J,∑j∈J,max (h-|x i-x j|) 0*w h:=by
      apply intervalIntegral.integral_mono_on H0 (D.const_mul _) GI
      intro h hh
      rcases eq_or_lt_of_le hh.1 with Z|Z
      · rw [←Z]
        simp [w,abs_nonneg,max_eq_right]
      · have L:=actual_triangle_cell_lower J x LU.le Z X
        have Y:=mul_le_mul_of_nonneg_right L (actual_split_physical_slope_weight_pos P A h).le
        change _*w h≤_ at Y
        simp only [Finset.sum_mul,actualTriangleOverlap] at Y
        convert Y using 1 <;> ring
    _=∑i∈J,∑j∈J,∫h in (0:ℝ)..H,max (h-|x i-x j|) 0*w h:=by
      rw [intervalIntegral.integral_finsetSum (fun i _=>G i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _=>F i j)]
    _≤_:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>actual_split_physical_triangle_kernel_lower P A _ H0

#print axioms actual_split_physical_triangle_kernel_lower
#print axioms actual_split_physical_cell_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
