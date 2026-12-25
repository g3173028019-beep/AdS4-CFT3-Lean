import AdS4CFT3.TwistedABJMActualTripledGenericSourceWorkContinuity
import AdS4CFT3.TwistedABJMActualTripledGenericShapeWorkSample

/-! # The true generic nonresonant shape-gap chamber contains open strict work failures
An explicit upper-equal anchor has the strict coefficient gap and a regular
strict natural-strip edge with negative actual centered local work. Open
persistence in the same real physical source chart gives an open set
with the same fixed local edge obstruction. By the existing density of
integer-independent balanced angles, this includes genuinely generic
nonresonant shape-gap sources. The mean correction is nonzero there as
well. This rules out the simple globally dissipative continuation of the
complementary method, but is not a claim of on-shell determinant failure. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

theorem selected_physical_chemical_continuous:Continuous selectedPhysicalChemicalAngle:=by
  apply continuous_pi
  intro a
  unfold selectedPhysicalChemicalAngle
  fun_prop

set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] actualShiftedPhysicalWork in
theorem actual_generic_work_open_shape_gap:
    ∃V:Set Angles,IsOpen V∧actualGenericWorkSample∈V∧∃z:ℂ,
      ∀α∈V,centralPrincipalAngles α∧centralPrincipalAngles (actualTripledNormalizedAngles α)∧
        9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α∧
        let φ:=selectedPhysicalChemicalAngle α
        actualSplitNaturalStrip (actualSplitLowerAngle φ) (actualSplitUpperAngle φ) z∧actualShiftedPhysicalWork φ z<0:=by
  let α0:=actualGenericWorkSample
  let φ0:=selectedPhysicalChemicalAngle α0
  have C:=actual_generic_work_sample_physical.2
  have C':centralPrincipalAngles (actualTripledNormalizedAngles α0):=
    (actual_tripled_normalized_principal α0 actual_generic_work_sample_physical.1 C).2
  obtain ⟨z,S,R,W⟩:=actual_generic_work_sample_negative_edge
  have Q:∀a,actualGenericShiftedQ φ0 z a≠1:=by
    intro a
    rw [actualGenericShiftedQ,←actual_generic_shifted_letter_cube]
    exact protected_letters_safe _ _ R (physical_fugacity_unit_ne_zero _ (actual_mixed_fugacity_unit φ0)) a
  have H:=actual_shifted_work_source_continuousAt φ0 z Q
  have Tφ:=selected_physical_chemical_continuous.continuousAt (x:=α0)
  have G:ContinuousAt (fun α=>actualShiftedPhysicalWork (selectedPhysicalChemicalAngle α) z) α0:=
    ContinuousAt.comp' (f:=selectedPhysicalChemicalAngle) H Tφ
  have Work:∀ᶠα in 𝓝 α0,actualShiftedPhysicalWork (selectedPhysicalChemicalAngle α) z<0:=
    G.eventually (gt_mem_nhds W)
  have Strip:∀ᶠα in 𝓝 α0,actualSplitNaturalStrip (actualSplitLowerAngle (selectedPhysicalChemicalAngle α))
    (actualSplitUpperAngle (selectedPhysicalChemicalAngle α)) z:=
    Tφ.eventually (actual_shifted_natural_strip_sources_evt φ0 z S)
  have L:=selected_shape_squared_continuous_at C
  have K:ContinuousAt (fun α:Angles=>9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)) α0:=
    continuousAt_const.mul ((selected_shape_squared_continuous_at C').comp actual_tripled_normalized_continuous.continuousAt)
  have Gap:=K.eventually_lt L actual_generic_work_sample_shape_gap
  have O:∀ᶠα in 𝓝 α0,centralPrincipalAngles α:=central_principal_angles_open.mem_nhds C
  have P:∀ᶠα in 𝓝 α0,centralPrincipalAngles (actualTripledNormalizedAngles α):=
    actual_tripled_normalized_continuous.continuousAt (central_principal_angles_open.mem_nhds C')
  obtain ⟨ε,hε,E⟩:=Metric.eventually_nhds_iff.mp (O.and (P.and (Gap.and (Strip.and Work))))
  exact ⟨Metric.ball α0 ε,Metric.isOpen_ball,Metric.mem_ball_self hε,z,fun α A=>E (Metric.mem_ball.mp A)⟩

set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] actualShiftedPhysicalWork in
theorem actual_generic_independent_shape_work_failure:
    ∃α:Angles,principalAngles α∧centralPrincipalAngles α∧integerIndependent α∧
      centralPrincipalAngles (actualTripledNormalizedAngles α)∧
      9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α∧
      let φ:=selectedPhysicalChemicalAngle α
      meanCorrection (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))≠0∧
      ∃z:ℂ,actualSplitNaturalStrip (actualSplitLowerAngle φ) (actualSplitUpperAngle φ) z∧
        regular (powered 3 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))) ((actualGenericShiftedLift φ z)^3)∧
        actualShiftedPhysicalWork φ z<0:=by
  obtain ⟨V,O,M,z,H⟩:=actual_generic_work_open_shape_gap
  obtain ⟨α,A,P,I⟩:=every_principal_angle_neighborhood_has_independent_point actual_generic_work_sample_physical.1 O M
  obtain ⟨C,C',Gap,S,W⟩:=H α A
  refine ⟨α,P,C,I,C',Gap,actual_independent_mixed_mean_ne_zero α P C I,z,S,?_,W⟩
  rw [actual_tripled_mixed_powered_fugacities,actual_generic_shifted_lift_cube]
  have P':∀a,0<selectedPhysicalChemicalAngle α a∧selectedPhysicalChemicalAngle α a<Real.pi:=by
    intro a
    unfold selectedPhysicalChemicalAngle
    exact ⟨mul_pos (by positivity) (C a).1,by linarith [mul_lt_mul_of_pos_left (C a).2 (by positivity:0<2*Real.pi)]⟩
  exact actual_split_physical_matter_regular _ P' (selected_physical_chemical_angle_principal P).2 z S

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_generic_independent_shape_work_failure
