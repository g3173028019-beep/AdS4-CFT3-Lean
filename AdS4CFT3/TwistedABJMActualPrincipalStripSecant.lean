import AdS4CFT3.TwistedABJMActualPrincipalStripLogEdge
/-! # Exact finite secants for the genuine four-flavor principal logarithm

The actual oriented-angle domain is convex in the unwrapped
complex log ratio. Along any straight segment, the original
four-flavor derivative is strictly dissipative. The finite
difference of the original log matter is the averaged genuine
derivative times the endpoint displacement. The mean score
remains strictly dissipative over the entire segment, not
merely at an approximate or exact root.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Filter MeasureTheory

def actualPrincipalLogSegment(a b:ℂ)(t:ℝ):ℂ:=a+(t:ℂ)*(b-a)

def actualPrincipalLogSlope(θ:Fin 4→ℝ)(s:ℂ):ℂ:=
  fourSlope (actualPhysicalAngleFugacity θ) (Complex.exp s)

def actualPrincipalSecantAverage(θ:Fin 4→ℝ)(a b:ℂ):ℂ:=
  ∫t in (0:ℝ)..1,actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)

private theorem convex_real_open_interval {x y lo hi t:ℝ}
    (X:lo<x∧x<hi)(Y:lo<y∧y<hi)(T:t∈Icc 0 1):
    lo<(1-t)*x+t*y∧(1-t)*x+t*y<hi:=by
  have L:min x y≤(1-t)*x+t*y:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr (min_le_left x y)),
      mul_nonneg T.1 (sub_nonneg.mpr (min_le_right x y))]
  have U:(1-t)*x+t*y≤max x y:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr (le_max_left x y)),
      mul_nonneg T.1 (sub_nonneg.mpr (le_max_right x y))]
  exact ⟨(lt_min X.1 Y.1).trans_le L,U.trans_lt (max_lt X.2 Y.2)⟩

theorem actual_principal_segment_imag(a b:ℂ)(t:ℝ):
    (actualPrincipalLogSegment a b t).im=(1-t)*a.im+t*b.im:=by
  simp [actualPrincipalLogSegment,Complex.mul_im]
  ring

theorem actual_principal_strip_segment(θ:Fin 4→ℝ){a b:ℂ}
    (A:actualPrincipalEdgeStrip θ a)(B:actualPrincipalEdgeStrip θ b){t:ℝ}(T:t∈Icc 0 1):
    actualPrincipalEdgeStrip θ (actualPrincipalLogSegment a b t):=by
  have L0:=convex_real_open_interval A.1 B.1 T
  have L1:=convex_real_open_interval A.2.1 B.2.1 T
  have L2:=convex_real_open_interval A.2.2.1 B.2.2.1 T
  have L3:=convex_real_open_interval A.2.2.2 B.2.2.2 T
  unfold actualPrincipalEdgeStrip
  rw [actual_principal_segment_imag]
  rw [show θ 0-((1-t)*a.im+t*b.im)=(1-t)*(θ 0-a.im)+t*(θ 0-b.im) by ring,
    show θ 1-((1-t)*a.im+t*b.im)=(1-t)*(θ 1-a.im)+t*(θ 1-b.im) by ring,
    show (1-t)*a.im+t*b.im+θ 2=(1-t)*(a.im+θ 2)+t*(b.im+θ 2) by ring,
    show (1-t)*a.im+t*b.im+θ 3=(1-t)*(a.im+θ 3)+t*(b.im+θ 3) by ring]
  exact ⟨L0,L1,L2,L3⟩

theorem actual_principal_slope_log_eq_tangent(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    actualPrincipalLogSlope θ s=tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp s):=
  (actual_slope_orientations _ _ (actual_principal_log_edge_regular θ s H) (fun _=>Complex.exp_ne_zero _)).symm

theorem actual_principal_log_slope_continuousAt(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    ContinuousAt (actualPrincipalLogSlope θ) s:=by
  have A(a:Fin 4):ContinuousAt (fun v:ℂ=>actualPrincipalLogLetter θ v a) s:=by
    fin_cases a <;>simp [actualPrincipalLogLetter] <;>fun_prop
  have C (a:Fin 4):ContinuousAt (fun v:ℂ=>chiralSlope (actualPrincipalLogLetter θ v a)) s:=
    (A a).div (continuousAt_const.sub (A a)) (actual_principal_log_letter_nonzero_factor θ s H a)
  have E:actualPrincipalLogSlope θ=fun v=>
      chiralSlope (actualPrincipalLogLetter θ v 0)+chiralSlope (actualPrincipalLogLetter θ v 1)-
      chiralSlope (actualPrincipalLogLetter θ v 2)-chiralSlope (actualPrincipalLogLetter θ v 3):=by
    funext v
    simp only [actualPrincipalLogSlope,fourSlope,orientationDifference,actual_principal_log_letter_normalized]
  rw [E]
  exact (((C 0).add (C 1)).sub (C 2)).sub (C 3)

theorem actual_principal_log_secant_continuous(θ:Fin 4→ℝ){a b:ℂ}
    (A:actualPrincipalEdgeStrip θ a)(B:actualPrincipalEdgeStrip θ b):
    ContinuousOn (fun t:ℝ=>actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)) (Icc 0 1):=by
  intro t T
  have C:Continuous (fun t:ℝ=>actualPrincipalLogSegment a b t):=by unfold actualPrincipalLogSegment;fun_prop
  exact ((actual_principal_log_slope_continuousAt θ _ (actual_principal_strip_segment θ A B T)).comp C.continuousAt).continuousWithinAt

attribute [local irreducible] actualPrincipalLogEdge actualPrincipalLogSlope in
set_option maxHeartbeats 1000000 in
theorem actual_principal_log_segment_deriv(θ:Fin 4→ℝ){a b:ℂ}{t:ℝ}
    (H:actualPrincipalEdgeStrip θ (actualPrincipalLogSegment a b t)):
    HasDerivAt (fun u:ℝ=>actualPrincipalLogEdge θ (actualPrincipalLogSegment a b u))
      (actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)*(b-a)) t:=by
  have D:=actual_principal_log_edge_deriv θ (actualPrincipalLogSegment a b t) H
  rw [←actual_principal_slope_log_eq_tangent θ _ H] at D
  change HasDerivAt (actualPrincipalLogEdge θ) (actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)) (a+(t:ℂ)*(b-a)) at D
  have E:HasDerivAt (fun u:ℂ=>a+u*(b-a)) (b-a) (t:ℂ):=by
    simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (b-a)).const_add a
  have DE:HasDerivAt (fun u:ℂ=>actualPrincipalLogEdge θ (a+u*(b-a)))
      (actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)*(b-a)) (t:ℂ):=
    D.comp (t:ℂ) E
  exact DE.comp_ofReal

attribute [local irreducible] actualPrincipalLogEdge actualPrincipalLogSlope in
set_option maxHeartbeats 1000000 in
theorem actual_principal_log_secant_dissipative(θ:Fin 4→ℝ){a b:ℂ}
    (A:actualPrincipalEdgeStrip θ a)(B:actualPrincipalEdgeStrip θ b):
    actualPrincipalLogEdge θ b-actualPrincipalLogEdge θ a=
      actualPrincipalSecantAverage θ a b*(b-a)∧0< -(actualPrincipalSecantAverage θ a b).im:=by
  let g:=fun t:ℝ=>actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)
  have C:ContinuousOn g (Icc 0 1):=actual_principal_log_secant_continuous θ A B
  have gi:IntervalIntegrable g volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using C
  have neg(t:ℝ)(T:t∈Icc 0 1):0< -(g t).im:=by
    change 0< -(actualPrincipalLogSlope θ (actualPrincipalLogSegment a b t)).im
    rw [actual_principal_slope_log_eq_tangent θ _ (actual_principal_strip_segment θ A B T)]
    exact actual_principal_log_edge_strict_dissipation θ _ (actual_principal_strip_segment θ A B T)
  constructor
  · have D(t:ℝ)(T:t∈uIcc 0 1):
        HasDerivAt (fun u:ℝ=>actualPrincipalLogEdge θ (actualPrincipalLogSegment a b u)) (g t*(b-a)) t:=by
      rw [uIcc_of_le (by norm_num)] at T
      exact actual_principal_log_segment_deriv θ (actual_principal_strip_segment θ A B T)
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt D (gi.mul_const (b-a))
    rw [intervalIntegral.integral_mul_const] at E
    have Z:actualPrincipalLogSegment a b 0=a:=by simp [actualPrincipalLogSegment]
    have O:actualPrincipalLogSegment a b 1=b:=by simp [actualPrincipalLogSegment]
    rw [Z,O] at E
    exact E.symm
  · have p:=intervalIntegral.integral_pos (show (0:ℝ)<1 by norm_num) ((Complex.continuous_im.comp_continuousOn C).neg)
      (fun t T=>(neg t ⟨T.1.le,T.2⟩).le) ⟨0,⟨le_rfl,by norm_num⟩,neg 0 ⟨le_rfl,by norm_num⟩⟩
    change 0<∫t in (0:ℝ)..1,-(g t).im at p
    rw [intervalIntegral.integral_neg] at p
    have E:(∫t in (0:ℝ)..1,(g t).im)=(∫t in (0:ℝ)..1,g t).im:=intervalIntegral.intervalIntegral_im gi
    rw [E] at p
    exact p

#print axioms actual_principal_log_secant_dissipative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
