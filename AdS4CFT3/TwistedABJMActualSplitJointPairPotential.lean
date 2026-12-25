import AdS4CFT3.TwistedABJMActualSplitNaturalOccupancy
import AdS4CFT3.TwistedABJMActualNaturalAggregateInjectivity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
/-! # Genuine split ABJM pair potential on the full natural asymmetric strip
The exact physical aggregate log is holomorphic throughout this enlarged
strip. Its oriented complex rectangle integral gives path-order
independence and genuine derivatives W and −R/(2π). Its strict physical
dissipation supplies radial convexity and angular concavity, needed for the
split finite-rank minimax with no extra pairwise chemical restrictions.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Complex MeasureTheory intervalIntegral

def actualSplitAllowedAngles(a b:ℝ):Set ℝ:=
  Ioo (-b) a

def actualSplitRealMatter(a b:ℝ)(t α:ℝ):ℝ:=
  (actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α t)).re

def actualSplitJointPairPotential(a b:ℝ)(t α:ℝ):ℝ:=
  actualSplitNaturalPrimitive a b α 0 t-
    (∫u in (0:ℝ)..α,actualSplitRealMatter a b 0 u)/(2*Real.pi)

theorem actual_split_allowed_angle_strip(a b:ℝ)(t α:ℝ):
    actualSplitNaturalStrip a b (actualFixedAngleLogPoint α t)↔α∈actualSplitAllowedAngles a b:=by
  simp [actualSplitNaturalStrip,actualSplitAllowedAngles,actualFixedAngleLogPoint,Complex.add_im,Complex.mul_im]

theorem actual_split_joint_matter_allowed_horizontal_continuous(a b:ℝ)(P:actualSplitNaturalParameters a b){α:ℝ}
    (A:α∈actualSplitAllowedAngles a b):
    Continuous (fun u:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)):=by
  rw [continuous_iff_continuousAt]
  intro u
  exact (actual_split_natural_log_deriv a b P _ ((actual_split_allowed_angle_strip a b u α).mpr A)).continuousAt.comp
    (show ContinuousAt (actualFixedAngleLogPoint α) u by unfold actualFixedAngleLogPoint;fun_prop)

attribute [local irreducible] actualSplitNaturalLogEdge in
set_option maxHeartbeats 400000 in
theorem actual_split_joint_matter_allowed_vertical_continuous(a b:ℝ)(P:actualSplitNaturalParameters a b)(t:ℝ):
    ContinuousOn (fun v:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v t)) (actualSplitAllowedAngles a b):=by
  intro v V
  let g(u:ℝ):ℂ:=actualFixedAngleLogPoint u t
  have F:ContinuousAt g v:=by unfold g actualFixedAngleLogPoint;fun_prop
  have H:ContinuousAt (actualSplitNaturalLogEdge a b) (g v):=
    (actual_split_natural_log_deriv a b P _ ((actual_split_allowed_angle_strip a b t v).mpr V)).continuousAt
  have R:ContinuousAt (fun u:ℝ=>actualSplitNaturalLogEdge a b (g u)) v:=H.comp F
  exact R.continuousWithinAt

theorem actual_split_joint_allowed_angle_uIcc(a b:ℝ){u₀ v₀:ℝ}
    (A:u₀∈actualSplitAllowedAngles a b)(B:v₀∈actualSplitAllowedAngles a b):
    uIcc u₀ v₀⊆actualSplitAllowedAngles a b:=by
  intro v V
  rcases mem_uIcc.mp V with H|H
  · exact ⟨A.1.trans_le H.1,H.2.trans_lt B.2⟩
  · exact ⟨B.1.trans_le H.1,H.2.trans_lt A.2⟩

attribute [local irreducible] actualSplitNaturalLogEdge in
set_option maxHeartbeats 700000 in
theorem actual_split_joint_pair_rectangle(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α:ℝ)
    (Z:(0:ℝ)∈actualSplitAllowedAngles a b)(A:α∈actualSplitAllowedAngles a b):
    (∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u)).im)-
      (∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)).im)+
      (∫v in (0:ℝ)..α,actualSplitRealMatter a b t v)-
      (∫v in (0:ℝ)..α,actualSplitRealMatter a b 0 v)=0:=by
  let z:ℂ:=0
  let w:=actualFixedAngleLogPoint α t
  have WR:w.re=t:=by simp [w,actualFixedAngleLogPoint,Complex.mul_re]
  have WI:w.im=α:=by simp [w,actualFixedAngleLogPoint,Complex.mul_im]
  have D:DifferentiableOn ℂ (actualSplitNaturalLogEdge a b) (Complex.Rectangle z w):=by
    intro u U
    have V:u.im∈uIcc (0:ℝ) α:=by
      rw [Complex.Rectangle,Complex.mem_reProdIm] at U
      simpa [z,WI] using U.2
    have S:actualSplitNaturalStrip a b u:=by
      change u.im∈actualSplitAllowedAngles a b
      exact actual_split_joint_allowed_angle_uIcc a b Z A V
    exact (actual_split_natural_log_deriv a b P u S).differentiableAt.differentiableWithinAt
  have F:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (actualSplitNaturalLogEdge a b) z w D
  have F0:=congrArg Complex.im F
  -- Rewrite the exact oriented horizontal and vertical paths.
  have H0:IntervalIntegrable (fun u:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u)) volume 0 t:=
    (actual_split_joint_matter_allowed_horizontal_continuous a b P Z).intervalIntegrable _ _
  have H1:IntervalIntegrable (fun u:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)) volume 0 t:=
    (actual_split_joint_matter_allowed_horizontal_continuous a b P A).intervalIntegrable _ _
  have V0:IntervalIntegrable (fun v:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v 0)) volume 0 α:=
    ((actual_split_joint_matter_allowed_vertical_continuous a b P 0).mono
      (actual_split_joint_allowed_angle_uIcc a b Z A)).intervalIntegrable
  have V1:IntervalIntegrable (fun v:ℝ=>actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v t)) volume 0 α:=
    ((actual_split_joint_matter_allowed_vertical_continuous a b P t).mono
      (actual_split_joint_allowed_angle_uIcc a b Z A)).intervalIntegrable
  rw [show z.re=0 by simp [z],show z.im=0 by simp [z],WR,WI] at F0
  simp only [smul_eq_mul] at F0
  -- Use equality of every explicit straight complex log chart.
  have F1:((∫u in (0:ℝ)..t,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u))-
    (∫u in (0:ℝ)..t,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u))+
    Complex.I*(∫v in (0:ℝ)..α,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v t))-
    Complex.I*(∫v in (0:ℝ)..α,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v 0))).im=0:=by
    simpa only [actualFixedAngleLogPoint,ofReal_zero,zero_mul,add_zero,zero_add] using F0
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] at F1
  have I0:(∫u in (0:ℝ)..t,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u)).im=
      ∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u)).im:=
    (intervalIntegral.intervalIntegral_im H0).symm
  have I1:(∫u in (0:ℝ)..t,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)).im=
      ∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)).im:=
    (intervalIntegral.intervalIntegral_im H1).symm
  have R0:(∫v in (0:ℝ)..α,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v 0)).re=
      ∫v in (0:ℝ)..α,actualSplitRealMatter a b 0 v:=(intervalIntegral.intervalIntegral_re V0).symm
  have R1:(∫v in (0:ℝ)..α,actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint v t)).re=
      ∫v in (0:ℝ)..α,actualSplitRealMatter a b t v:=(intervalIntegral.intervalIntegral_re V1).symm
  rwa [I0,I1,R0,R1] at F1

attribute [local irreducible] actualSplitNaturalLogEdge in
set_option maxHeartbeats 600000 in
theorem actual_split_joint_pair_alternate(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α:ℝ)
    (Z:(0:ℝ)∈actualSplitAllowedAngles a b)(A:α∈actualSplitAllowedAngles a b):
    actualSplitJointPairPotential a b t α=
      actualSplitNaturalPrimitive a b 0 0 t-
        (∫u in (0:ℝ)..α,actualSplitRealMatter a b t u)/(2*Real.pi):=by
  have E:=actual_split_joint_pair_rectangle a b P t α Z A
  have H(u₀:ℝ):actualSplitNaturalPrimitive a b u₀ 0 t=
      -(∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint u₀ u)).im)/(2*Real.pi):=by
    unfold actualSplitNaturalPrimitive actualSplitNaturalOccupancy
    simp only [sub_zero]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_neg]
  unfold actualSplitJointPairPotential
  rw [H α,H 0,←sub_div,←sub_div]
  have Q: -(∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α u)).im)-
      (∫u in (0:ℝ)..α,actualSplitRealMatter a b 0 u)=
      -(∫u in (0:ℝ)..t,(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint 0 u)).im)-
      (∫u in (0:ℝ)..α,actualSplitRealMatter a b t u):=by linarith
  exact congrArg (fun x:ℝ=>x/(2*Real.pi)) Q

theorem actual_split_joint_pair_radial_deriv(a b:ℝ)(P:actualSplitNaturalParameters a b)(α t:ℝ)
    (A:α∈actualSplitAllowedAngles a b):
    HasDerivAt (fun u=>actualSplitJointPairPotential a b u α)
      (actualSplitNaturalOccupancy a b α t) t:=by
  unfold actualSplitJointPairPotential
  simpa only [sub_zero] using
    (actual_split_occupancy_radial_primitive_deriv a b α 0 P ((actual_split_allowed_angle_strip a b 0 α).mpr A) t).sub_const
      ((∫u in (0:ℝ)..α,actualSplitRealMatter a b 0 u)/(2*Real.pi))

attribute [local irreducible] actualSplitNaturalLogEdge actualSplitNaturalPrimitive in
set_option maxHeartbeats 600000 in
theorem actual_split_joint_pair_angle_deriv(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α:ℝ)
    (Z:(0:ℝ)∈actualSplitAllowedAngles a b)(A:α∈actualSplitAllowedAngles a b):
    HasDerivAt (actualSplitJointPairPotential a b t) (-actualSplitRealMatter a b t α/(2*Real.pi)) α:=by
  have C:ContinuousOn (actualSplitRealMatter a b t) (actualSplitAllowedAngles a b):=
    Complex.continuous_re.comp_continuousOn (actual_split_joint_matter_allowed_vertical_continuous a b P t)
  have I:IntervalIntegrable (actualSplitRealMatter a b t) volume 0 α:=
    (C.mono (actual_split_joint_allowed_angle_uIcc a b Z A)).intervalIntegrable
  have Open:IsOpen (actualSplitAllowedAngles a b):=isOpen_Ioo
  have At:ContinuousAt (actualSplitRealMatter a b t) α:=(C α A).continuousAt (Open.mem_nhds A)
  have M:StronglyMeasurableAtFilter (actualSplitRealMatter a b t) (𝓝 α):=
    ContinuousOn.stronglyMeasurableAtFilter Open C α A
  have R:=intervalIntegral.integral_hasDerivAt_right I M At
  have F:HasDerivAt (fun v=>actualSplitNaturalPrimitive a b 0 0 t-
      (∫u in (0:ℝ)..v,actualSplitRealMatter a b t u)/(2*Real.pi))
      (-actualSplitRealMatter a b t α/(2*Real.pi)) α:=by
    simpa only [neg_div] using (R.div_const (2*Real.pi)).const_sub (actualSplitNaturalPrimitive a b 0 0 t)
  have E:(fun v=>actualSplitNaturalPrimitive a b 0 0 t-
      (∫u in (0:ℝ)..v,actualSplitRealMatter a b t u)/(2*Real.pi))=ᶠ[𝓝 α]
        actualSplitJointPairPotential a b t:=by
    filter_upwards [Open.mem_nhds A] with v V
    exact (actual_split_joint_pair_alternate a b P t v Z V).symm
  exact F.congr_of_eventuallyEq E.symm

theorem actual_split_joint_real_matter_angle_strict(a b:ℝ)(P:actualSplitNaturalParameters a b)(t:ℝ):
    StrictMonoOn (actualSplitRealMatter a b t) (actualSplitAllowedAngles a b):=by
  intro u₀ A v₀ B H
  obtain ⟨E,D⟩:=actual_split_secant_exact a b P
    ((actual_split_allowed_angle_strip a b t u₀).mpr A) ((actual_split_allowed_angle_strip a b t v₀).mpr B)
  have F:actualFixedAngleLogPoint v₀ t-actualFixedAngleLogPoint u₀ t=((v₀-u₀:ℝ):ℂ)*I:=by
    unfold actualFixedAngleLogPoint
    push_cast
    ring
  rw [F] at E
  have R:=congrArg Complex.re E
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_add] at R
  unfold actualSplitRealMatter
  have P:=mul_pos D (sub_pos.mpr H)
  linarith

theorem actual_split_joint_pair_radial_convex(a b:ℝ)(P:actualSplitNaturalParameters a b)(α:ℝ)
    (A:α∈actualSplitAllowedAngles a b):
    ConvexOn ℝ Set.univ (fun t=>actualSplitJointPairPotential a b t α):=by
  have D(t:ℝ):=actual_split_joint_pair_radial_deriv a b P α t A
  have C:Continuous (fun t=>actualSplitJointPairPotential a b t α):=continuous_iff_continuousAt.mpr fun t=>(D t).continuousAt
  have M:Monotone (deriv (fun t=>actualSplitJointPairPotential a b t α)):=by
    intro u₀ v₀ H
    rw [(D u₀).deriv,(D v₀).deriv]
    exact (actual_split_occupancy_phase_occupancy_strict_mono a b α P ((actual_split_allowed_angle_strip a b 0 α).mpr A)).monotone H
  exact (M.monotoneOn _).convexOn_of_deriv convex_univ C.continuousOn
    (fun t _=>(D t).differentiableAt.differentiableWithinAt)

theorem actual_split_joint_pair_angle_concave(a b:ℝ)(P:actualSplitNaturalParameters a b)(t:ℝ)
    (Z:(0:ℝ)∈actualSplitAllowedAngles a b):
    ConcaveOn ℝ (actualSplitAllowedAngles a b) (actualSplitJointPairPotential a b t):=by
  have D(α:ℝ)(A:α∈actualSplitAllowedAngles a b):=actual_split_joint_pair_angle_deriv a b P t α Z A
  have C:ContinuousOn (actualSplitJointPairPotential a b t) (actualSplitAllowedAngles a b):=
    fun α A=>(D α A).continuousAt.continuousWithinAt
  have M:AntitoneOn (deriv (actualSplitJointPairPotential a b t)) (interior (actualSplitAllowedAngles a b)):=by
    intro u₀ A v₀ B H
    rw [(D u₀ (interior_subset A)).deriv,(D v₀ (interior_subset B)).deriv]
    exact div_le_div_of_nonneg_right (neg_le_neg
      ((actual_split_joint_real_matter_angle_strict a b P t).monotoneOn (interior_subset A) (interior_subset B) H)) (by positivity)
  exact M.concaveOn_of_deriv (convex_Ioo _ _) C (fun α A=>(D α (interior_subset A)).differentiableAt.differentiableWithinAt)

#print axioms actual_split_joint_pair_rectangle
#print axioms actual_split_joint_pair_angle_deriv
#print axioms actual_split_joint_pair_angle_concave
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
