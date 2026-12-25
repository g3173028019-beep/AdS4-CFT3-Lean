import AdS4CFT3.TwistedABJMActualSplitNaturalPhaseTail
import AdS4CFT3.TwistedABJMActualPrincipalPhaseOccupancy
/-! # Actual split-angle phase occupancy and strict radial capacity primitive

The true natural strip admits the physical radial occupation W=−Im E/(2π)
in (0,1) with strictly positive derivative and uniform tail, independent of
angular clearance. Its primitive is coercive against every strict capacity
q∈[ε,1−ε], including the genuine split four-flavor matter ratios.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set MeasureTheory intervalIntegral

def actualSplitNaturalOccupancy(a b:ℝ)(α t:ℝ):ℝ:=
  -(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α t)).im/(2*Real.pi)

theorem actual_split_occupancy_strip(a b:ℝ)(α:ℝ)
    (S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))(t:ℝ):
    actualSplitNaturalStrip a b (actualFixedAngleLogPoint α t):=by
  unfold actualSplitNaturalStrip actualFixedAngleLogPoint at S ⊢
  simpa [Complex.add_im,Complex.mul_im] using S

theorem actual_split_occupancy_phase_occupancy_range(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)(S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))(t:ℝ):
    0<actualSplitNaturalOccupancy a b α t∧actualSplitNaturalOccupancy a b α t<1:=by
  have H:=actual_split_natural_phase_range a b P _ (actual_split_occupancy_strip a b α S t)
  have p:0<2*Real.pi:=by positivity
  unfold actualSplitNaturalOccupancy
  exact ⟨div_pos (by linarith [H.2]) p,(div_lt_iff₀ p).mpr (by linarith [H.1])⟩

theorem actual_split_occupancy_phase_occupancy_continuous(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)
    (S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0)):
    Continuous (actualSplitNaturalOccupancy a b α):=by
  rw [continuous_iff_continuousAt]
  intro t
  have D:ContinuousAt (actualSplitNaturalLogEdge a b) (actualFixedAngleLogPoint α t):=
    (actual_split_natural_log_deriv a b P _ (actual_split_occupancy_strip a b α S t)).continuousAt
  have F:Continuous (actualFixedAngleLogPoint α):=by unfold actualFixedAngleLogPoint;fun_prop
  exact ((Complex.continuous_im.continuousAt.comp (D.comp F.continuousAt)).neg).div_const _

theorem actual_split_occupancy_phase_occupancy_strict_mono(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)
    (S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0)):
    StrictMono (actualSplitNaturalOccupancy a b α):=by
  apply strictMono_of_deriv_pos
  intro t
  let s:=actualFixedAngleLogPoint α t
  let g:=actualSplitNaturalSlope a b s
  have H:=actual_split_natural_log_deriv a b P s (actual_split_occupancy_strip a b α S t)
  have D:HasDerivAt (fun z:ℂ=>actualSplitNaturalLogEdge a b (z+(α:ℂ)*I)) g (t:ℂ):=by
    simpa [s,g,actualFixedAngleLogPoint,Function.comp_def,mul_one] using H.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).add_const ((α:ℂ)*I))
  have E:HasDerivAt (fun x:ℝ=>(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α x)).im) g.im t:=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t D.comp_ofReal
  rw [show deriv (actualSplitNaturalOccupancy a b α) t= -g.im/(2*Real.pi) from (E.neg.div_const _).deriv]
  exact div_pos (actual_split_natural_slope_strict_dissipation a b P s (actual_split_occupancy_strip a b α S t)) (by positivity)

theorem actual_split_occupancy_phase_occupancy_tail(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)(S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))(t:ℝ):
    |actualSplitNaturalOccupancy a b α t-(if 0<t then 1 else 0)|≤8*Real.exp (-|t|):=by
  let s:=actualFixedAngleLogPoint α t
  have E:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have H:=actual_split_natural_phase_radial_tail a b P s (actual_split_occupancy_strip a b α S t)
  rw [E] at H
  have p:0<2*Real.pi:=by positivity
  have V:2*Real.pi*(actualSplitNaturalOccupancy a b α t-(if 0<t then 1 else 0))=
      -((actualSplitNaturalLogEdge a b s).im-(if 0<t then -(2*Real.pi) else 0)):=by
    unfold actualSplitNaturalOccupancy
    change 2*Real.pi*(-(actualSplitNaturalLogEdge a b s).im/(2*Real.pi)-_)=_
    split <;> field_simp [Real.pi_ne_zero] <;>ring
  have H':2*Real.pi*|actualSplitNaturalOccupancy a b α t-(if 0<t then 1 else 0)|≤16*Real.pi*Real.exp (-|t|):=by
    rw [←abs_of_pos p,←abs_mul,V,abs_neg]
    exact H
  apply le_of_mul_le_mul_left _ p
  linarith [H']

def actualSplitNaturalPrimitive(a b:ℝ)(α q t:ℝ):ℝ:=
  ∫u in (0:ℝ)..t,actualSplitNaturalOccupancy a b α u-q

theorem actual_split_occupancy_radial_primitive_deriv(a b:ℝ)(α q:ℝ)(P:actualSplitNaturalParameters a b)
    (S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))(t:ℝ):
    HasDerivAt (actualSplitNaturalPrimitive a b α q) (actualSplitNaturalOccupancy a b α t-q) t:=by
  have C:Continuous (fun u:ℝ=>actualSplitNaturalOccupancy a b α u-q):=
    (actual_split_occupancy_phase_occupancy_continuous a b α P S).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem actual_split_occupancy_radial_primitive_continuous(a b:ℝ)(α q:ℝ)(P:actualSplitNaturalParameters a b)
    (S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0)):
    Continuous (actualSplitNaturalPrimitive a b α q):=
  continuous_iff_continuousAt.mpr fun t=>(actual_split_occupancy_radial_primitive_deriv a b α q P S t).continuousAt

theorem actual_split_occupancy_phase_positive_tail_lower(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)(S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))
    {t:ℝ}(T:0≤t):
    1-8*Real.exp (-t)≤actualSplitNaturalOccupancy a b α t:=by
  by_cases h:0<t
  · have E:=actual_split_occupancy_phase_occupancy_tail a b α P S t
    rw [if_pos h,abs_of_nonneg T] at E
    linarith [(abs_le.mp E).1]
  · have e:t=0:=by linarith
    rw [e,neg_zero,Real.exp_zero]
    linarith [(actual_split_occupancy_phase_occupancy_range a b α P S 0).1]

theorem actual_split_occupancy_phase_negative_tail_upper(a b:ℝ)(α:ℝ)
    (P:actualSplitNaturalParameters a b)(S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))
    {t:ℝ}(T:t≤0):
    actualSplitNaturalOccupancy a b α t≤8*Real.exp t:=by
  have E:=actual_split_occupancy_phase_occupancy_tail a b α P S t
  rw [if_neg (not_lt_of_ge T),sub_zero,abs_of_nonpos T,neg_neg] at E
  exact (le_abs_self _).trans E

theorem actual_split_occupancy_radial_primitive_coercive(a b:ℝ)(α q:ℝ)
    (P:actualSplitNaturalParameters a b)(S:actualSplitNaturalStrip a b (actualFixedAngleLogPoint α 0))
    {ε:ℝ}(Q0:ε≤q)(Q1:ε≤1-q)(t:ℝ):
    ε*|t|-8≤actualSplitNaturalPrimitive a b α q t:=by
  have P0:actualSplitNaturalPrimitive a b α q 0=0:=by simp [actualSplitNaturalPrimitive]
  by_cases T:0≤t
  · let g(u:ℝ):ℝ:=actualSplitNaturalPrimitive a b α q u-ε*u+8-8*Real.exp (-u)
    have D(x:ℝ):HasDerivAt g (actualSplitNaturalOccupancy a b α x-q-ε+8*Real.exp (-x)) x:=by
      have A:=(actual_split_occupancy_radial_primitive_deriv a b α q P S x).sub ((hasDerivAt_id' x).const_mul ε)
      have E:=((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id' x).neg)).const_mul 8
      convert (A.add_const 8).sub E using 1 <;> try (solve | ring)
      all_goals (funext u;unfold g;simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] <;> ring)
    have C:Continuous g:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
    have M:MonotoneOn g (Ici 0):=by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) C.continuousOn
        (fun x _=>(D x).differentiableAt.differentiableWithinAt)
      intro x X
      have X':0≤x:=interior_subset X
      rw [(D x).deriv]
      linarith [actual_split_occupancy_phase_positive_tail_lower a b α P S X',Q1]
    have E:=M (show (0:ℝ)∈Ici 0 by simp) (show t∈Ici 0 from T) T
    unfold g at E
    rw [P0] at E
    rw [abs_of_nonneg T]
    simp only [mul_zero,sub_self,zero_add,neg_zero,Real.exp_zero,mul_one] at E
    linarith [Real.exp_pos (-t)]
  · have T':t≤0:=le_of_not_ge T
    let g(u:ℝ):ℝ:=actualSplitNaturalPrimitive a b α q u+ε*u+8-8*Real.exp u
    have D(x:ℝ):HasDerivAt g (actualSplitNaturalOccupancy a b α x-q+ε-8*Real.exp x) x:=by
      have A:=(actual_split_occupancy_radial_primitive_deriv a b α q P S x).add ((hasDerivAt_id' x).const_mul ε)
      have E:=(Real.hasDerivAt_exp x).const_mul 8
      convert (A.add_const 8).sub E using 1 <;> try (solve | ring)
      all_goals (funext u;unfold g;simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] <;> ring)
    have C:Continuous g:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
    have M:AntitoneOn g (Iic 0):=by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) C.continuousOn
        (fun x _=>(D x).differentiableAt.differentiableWithinAt)
      intro x X
      have X':x≤0:=interior_subset X
      rw [(D x).deriv]
      linarith [actual_split_occupancy_phase_negative_tail_upper a b α P S X',Q0]
    have E:=M (show t∈Iic 0 from T') (show (0:ℝ)∈Iic 0 by simp) T'
    unfold g at E
    rw [P0] at E
    rw [abs_of_nonpos T']
    simp only [mul_zero,add_zero,zero_add,Real.exp_zero,mul_one] at E
    linarith [Real.exp_pos t]

#print axioms actual_split_occupancy_phase_occupancy_strict_mono
#print axioms actual_split_occupancy_radial_primitive_coercive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
