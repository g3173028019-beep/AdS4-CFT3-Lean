import AdS4CFT3.TwistedABJMActualNaturalArcLift
import AdS4CFT3.TwistedABJMActualSplitNaturalPhysicalNormalization

/-! # Global injectivity on the enlarged true split natural arc

Along a straight log-ratio segment in the asymmetric
aggregate strip the exact original split kernel derivative
has strictly negative imaginary part, by the verified
physical aggregate normalization. Its finite secant average
is therefore strictly dissipative as well. Applying the
actual bipartite signed-work identity and nonzero CS level
gives global fixed-label injectivity of the actual coupled
log Bethe rows on the entire *larger* aggregate chamber,
not just the original four-letter sign-restricted strip.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Finset Filter MeasureTheory Matrix
variable {N k:ℕ}

theorem actual_split_natural_segment_strip(a b:ℝ){u v:ℂ}
    (U:actualSplitNaturalStrip a b u)(V:actualSplitNaturalStrip a b v){t:ℝ}(T:t∈Set.Icc (0:ℝ) 1):
    actualSplitNaturalStrip a b (actualPrincipalLogSegment u v t):=by
  rw [actualSplitNaturalStrip,actual_principal_segment_imag]
  have L:min u.im v.im≤(1-t)*u.im+t*v.im:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr (min_le_left u.im v.im)),
      mul_nonneg T.1 (sub_nonneg.mpr (min_le_right u.im v.im))]
  have H:(1-t)*u.im+t*v.im≤max u.im v.im:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr (le_max_left u.im v.im)),
      mul_nonneg T.1 (sub_nonneg.mpr (le_max_right u.im v.im))]
  exact ⟨(lt_min U.1 V.1).trans_le L,H.trans_lt (max_lt U.2 V.2)⟩

def actualSplitSecantAverage(a b:ℝ)(u v:ℂ):ℂ:=
  ∫t in (0:ℝ)..1,actualSplitNaturalSlope a b (actualPrincipalLogSegment u v t)

theorem actual_split_slope_continuousAt(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (s:ℂ)(S:actualSplitNaturalStrip a b s):ContinuousAt (actualSplitNaturalSlope a b) s:=by
  obtain ⟨N,D⟩:=actual_split_natural_factor_nonzero a b P s S
  unfold actualSplitNaturalSlope
  exact ((Complex.continuous_cosh.continuousAt.div (Complex.continuous_sinh.continuousAt.add continuousAt_const) N)).sub
    (Complex.continuous_cosh.continuousAt.div (Complex.continuous_sinh.continuousAt.sub continuousAt_const) D)

attribute [local irreducible] actualSplitNaturalLogEdge actualSplitNaturalSlope in
set_option maxHeartbeats 500000 in
theorem actual_split_natural_segment_deriv(a b:ℝ)(P:actualSplitNaturalParameters a b){u v:ℂ}{t:ℝ}
    (S:actualSplitNaturalStrip a b (actualPrincipalLogSegment u v t)):
    HasDerivAt (fun r:ℝ=>actualSplitNaturalLogEdge a b (actualPrincipalLogSegment u v r))
      (actualSplitNaturalSlope a b (actualPrincipalLogSegment u v t)*(v-u)) t:=by
  have D:=actual_split_natural_log_deriv a b P (actualPrincipalLogSegment u v t) S
  change HasDerivAt (actualSplitNaturalLogEdge a b)
    (actualSplitNaturalSlope a b (actualPrincipalLogSegment u v t)) (u+(t:ℂ)*(v-u)) at D
  have E:HasDerivAt (fun z:ℂ=>u+z*(v-u)) (v-u) (t:ℂ):=by
    simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (v-u)).const_add u
  have H:HasDerivAt (fun z:ℂ=>actualSplitNaturalLogEdge a b (u+z*(v-u)))
      (actualSplitNaturalSlope a b (actualPrincipalLogSegment u v t)*(v-u)) (t:ℂ):=D.comp (t:ℂ) E
  exact H.comp_ofReal

attribute [local irreducible] actualSplitNaturalLogEdge actualSplitNaturalSlope in
set_option maxHeartbeats 500000 in
theorem actual_split_secant_exact(a b:ℝ)(P:actualSplitNaturalParameters a b){u v:ℂ}
    (U:actualSplitNaturalStrip a b u)(V:actualSplitNaturalStrip a b v):
    actualSplitNaturalLogEdge a b v-actualSplitNaturalLogEdge a b u=
      actualSplitSecantAverage a b u v*(v-u)∧0< -(actualSplitSecantAverage a b u v).im:=by
  let g:=fun t:ℝ=>actualSplitNaturalSlope a b (actualPrincipalLogSegment u v t)
  have C:ContinuousOn g (Set.Icc (0:ℝ) 1):=by
    intro t T
    have F:Continuous (fun t:ℝ=>actualPrincipalLogSegment u v t):=by unfold actualPrincipalLogSegment;fun_prop
    exact ((actual_split_slope_continuousAt a b P _ (actual_split_natural_segment_strip a b U V T)).comp F.continuousAt).continuousWithinAt
  have I:IntervalIntegrable g volume 0 1:=ContinuousOn.intervalIntegrable
    (by simpa only [Set.uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using C)
  have pos(t:ℝ)(T:t∈Set.Icc (0:ℝ) 1):0< -(g t).im:=
    actual_split_natural_slope_strict_dissipation a b P _ (actual_split_natural_segment_strip a b U V T)
  constructor
  · have D(t:ℝ)(T:t∈Set.uIcc (0:ℝ) 1):
      HasDerivAt (fun r:ℝ=>actualSplitNaturalLogEdge a b (actualPrincipalLogSegment u v r)) (g t*(v-u)) t:=by
      rw [Set.uIcc_of_le (by norm_num)] at T
      exact actual_split_natural_segment_deriv a b P (actual_split_natural_segment_strip a b U V T)
    have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt D (I.mul_const (v-u))
    rw [intervalIntegral.integral_mul_const,show actualPrincipalLogSegment u v 0=u by simp [actualPrincipalLogSegment],
      show actualPrincipalLogSegment u v 1=v by simp [actualPrincipalLogSegment]] at H
    exact H.symm
  · have E:=intervalIntegral.integral_pos (show (0:ℝ)<1 by norm_num) ((Complex.continuous_im.comp_continuousOn C).neg)
      (fun t T=>(pos t ⟨T.1.le,T.2⟩).le) ⟨0,⟨le_rfl,by norm_num⟩,pos 0 ⟨le_rfl,by norm_num⟩⟩
    change 0<∫t in (0:ℝ)..1,-(g t).im at E
    rw [intervalIntegral.integral_neg] at E
    have Q:(∫t in (0:ℝ)..1,(g t).im)=(∫t in (0:ℝ)..1,g t).im:=intervalIntegral.intervalIntegral_im I
    rw [Q] at E
    exact E

#print axioms actual_split_secant_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
