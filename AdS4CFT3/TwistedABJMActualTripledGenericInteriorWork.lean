import AdS4CFT3.TwistedABJMActualTripledGenericWallWork
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Strict actual original natural-strip local work obstruction
The previous exact wall edge is not a singular matter edge: all q≠1.
Its negative physical signed work persists by continuity for some strict
interior edge of the actual original natural strip. The true original
four-flavor regularity follows from the existing natural-strip theorem.
Thus edgewise four-letter positive dissipation is false even on a real
physical strict natural strip. This is not a full on-shell determinant
counterexample, and does not imply a true selected root reaches this edge. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

def wallRadialLine(s:ℝ):ℂ:=(Real.log 2:ℂ)+I*(s:ℂ)

theorem wallRadialLine_at_wall:wallRadialLine (-Real.pi/2)=actualLowerWallEdge:=by
  unfold wallRadialLine actualLowerWallEdge
  push_cast
  ring

theorem continuousAt_actual_shifted_d(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4)(R:actualGenericShiftedQ φ z a≠1):
    ContinuousAt (fun v:ℂ=>actualShiftedD φ v a) z:=by
  simp_rw [actual_shifted_d_formula]
  have H:Continuous (fun v:ℂ=>actualGenericShiftedQ φ v a):=by unfold actualGenericShiftedQ;fun_prop
  have N:Continuous (fun v:ℂ=>3*(actualGenericShiftedQ φ v a).im):=by fun_prop
  have D:Continuous (fun v:ℂ=>Complex.normSq (1-actualGenericShiftedQ φ v a)):=
    Complex.continuous_normSq.comp (continuous_const.sub H)
  exact continuousAt_const.mul (N.continuousAt.div D.continuousAt (Complex.normSq_pos.mpr (sub_ne_zero.mpr R.symm)).ne')

theorem continuousAt_actual_shifted_work(φ:Fin 4→ℝ)(z:ℂ)(R:∀a,actualGenericShiftedQ φ z a≠1):
    ContinuousAt (actualShiftedPhysicalWork φ) z:=by
  unfold actualShiftedPhysicalWork fourLocalWork
  simp only [Fin.sum_univ_four]
  exact (((continuousAt_actual_shifted_d φ z 0 (R 0)).mul continuousAt_const).add
    ((continuousAt_actual_shifted_d φ z 1 (R 1)).mul continuousAt_const)).add
    ((continuousAt_actual_shifted_d φ z 2 (R 2)).mul continuousAt_const) |>.add
    ((continuousAt_actual_shifted_d φ z 3 (R 3)).mul continuousAt_const)

theorem negative_continuous_right_of_wall {f:ℝ→ℝ}{s0 upper:ℝ}(L:s0<upper)
    (CF:ContinuousAt f s0)(F:f s0<0):∃s,s0<s∧s<upper∧f s<0:=by
  obtain ⟨ε,E0,EE⟩:=Metric.eventually_nhds_iff.mp (CF.eventually (gt_mem_nhds F))
  let h:=min (ε/2) ((upper-s0)/2)
  have h0:0<h:=lt_min (by positivity) (by linarith)
  have hE:h<ε:=(min_le_left _ _).trans_lt (by linarith)
  have hA:s0+h<upper:=by
    have G:h≤(upper-s0)/2:=min_le_right _ _
    linarith
  have U:dist (s0+h) s0<ε:=by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos h0]
    exact hE
  exact ⟨s0+h,by linarith,hA,EE U⟩

set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] actualShiftedPhysicalWork in
theorem actual_upper_equal_strict_interior_negative_work(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c):
    ∃z:ℂ,actualSplitNaturalStrip (actualSplitLowerAngle (actualUpperEqualSplit a c))
      (actualSplitUpperAngle (actualUpperEqualSplit a c)) z∧
      regular (powered 3 (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualUpperEqualSplit a c))))
        ((actualGenericShiftedLift (actualUpperEqualSplit a c) z)^3)∧
      actualShiftedPhysicalWork (actualUpperEqualSplit a c) z<0:=by
  let φ:=actualUpperEqualSplit a c
  let A0:=actualUpperEqualA a c
  let f(s:ℝ):ℝ:=actualShiftedPhysicalWork φ (wallRadialLine s)
  let s0:ℝ:= -Real.pi/2
  have CT:ContinuousAt (actualShiftedPhysicalWork φ) actualLowerWallEdge:=
    continuousAt_actual_shifted_work φ _ (actual_wall_q_not_one a c A C' AC)
  have CL:ContinuousAt wallRadialLine s0:=by unfold wallRadialLine;fun_prop
  have CT':ContinuousAt (actualShiftedPhysicalWork φ) (wallRadialLine s0):=by
    change ContinuousAt _ (wallRadialLine (-Real.pi/2))
    rw [wallRadialLine_at_wall]
    exact CT
  have CF:ContinuousAt f s0:=CT'.comp CL
  have F:f s0<0:=by
    unfold f s0
    rw [wallRadialLine_at_wall]
    exact actual_upper_equal_wall_negative_work a c A A' C C' AC
  have BP:=upper_equal_A_bounds a c A C' AC
  have L:s0<A0:=by dsimp [s0,A0];linarith [BP.1,Real.pi_pos]
  obtain ⟨s,SL,SU,W⟩:=negative_continuous_right_of_wall L CF F
  let z:=wallRadialLine s
  have S:actualSplitNaturalStrip (actualSplitLowerAngle φ) (actualSplitUpperAngle φ) z:=by
    rw [(actual_upper_equal_strip a c AC).1,(actual_upper_equal_strip a c AC).2]
    change -(Real.pi/2)<z.im∧z.im<A0
    have Z:z.im=s:=by
      change ((Real.log (2:ℝ):ℂ)+I*(s:ℂ)).im=s
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
    rw [Z]
    constructor
    · dsimp [s0] at SL
      linarith only [SL]
    · exact SU
  refine ⟨z,S,?_,W⟩
  rw [actual_tripled_mixed_powered_fugacities,actual_generic_shifted_lift_cube]
  have P:=actual_upper_equal_physical a c A A' C C'
  exact actual_split_physical_matter_regular φ P.1 P.2 z S

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_upper_equal_strict_interior_negative_work
