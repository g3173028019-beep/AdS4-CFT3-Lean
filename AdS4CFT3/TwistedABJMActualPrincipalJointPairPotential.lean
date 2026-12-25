import AdS4CFT3.TwistedABJMActualPrincipalPhaseOccupancy
import AdS4CFT3.TwistedABJMActualPrincipalCenterBallMargin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
/-! # Actual Yang–Yang pair potential in the true principal strip

Integrate the genuine holomorphic unwrapped logarithmic matter
along a real and an imaginary segment. Cauchy–Goursat on the
actual principal strip rectangle gives exact equality of the two
path orderings. Its real scalar potential then has original
radial derivative W=−Im E/(2π) and original angular derivative
−Re E/(2π). The actual dissipative secant makes the potential
convex in the real radial direction and concave in the angular
direction. This is the correct finite microscopic saddle
functional, not a continuum or mean-field postulate.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Complex MeasureTheory intervalIntegral

def actualPrincipalAllowedAngles(θ:Fin 4→ℝ):Set ℝ:=
  Ioo (actualPrincipalPairedLower θ) (actualPrincipalPairedUpper θ)

def actualPrincipalRealMatter(θ:Fin 4→ℝ)(t α:ℝ):ℝ:=
  (actualPrincipalLogEdge θ (actualFixedAngleLogPoint α t)).re

def actualPrincipalJointPairPotential(θ:Fin 4→ℝ)(t α:ℝ):ℝ:=
  actualFixedAngleRadialPrimitive θ α 0 t-
    (∫u in (0:ℝ)..α,actualPrincipalRealMatter θ 0 u)/(2*Real.pi)

theorem actual_allowed_angle_strip(θ:Fin 4→ℝ)(t α:ℝ):
    actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α t)↔α∈actualPrincipalAllowedAngles θ:=by
  rw [actual_principal_edge_strip_interval]
  simp [actualPrincipalAllowedAngles,actualFixedAngleLogPoint,Complex.add_im,Complex.mul_im]

theorem actual_principal_matter_allowed_horizontal_continuous(θ:Fin 4→ℝ){α:ℝ}
    (A:α∈actualPrincipalAllowedAngles θ):
    Continuous (fun u:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)):=by
  rw [continuous_iff_continuousAt]
  intro u
  exact (actual_principal_log_edge_deriv θ _ ((actual_allowed_angle_strip θ u α).mpr A)).continuousAt.comp
    (show ContinuousAt (actualFixedAngleLogPoint α) u by unfold actualFixedAngleLogPoint;fun_prop)

attribute [local irreducible] actualPrincipalLogEdge in
set_option maxHeartbeats 400000 in
theorem actual_principal_matter_allowed_vertical_continuous(θ:Fin 4→ℝ)(t:ℝ):
    ContinuousOn (fun v:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint v t)) (actualPrincipalAllowedAngles θ):=by
  intro v V
  let g(u:ℝ):ℂ:=actualFixedAngleLogPoint u t
  have F:ContinuousAt g v:=by unfold g actualFixedAngleLogPoint;fun_prop
  have H:ContinuousAt (actualPrincipalLogEdge θ) (g v):=
    (actual_principal_log_edge_deriv θ _ ((actual_allowed_angle_strip θ t v).mpr V)).continuousAt
  have R:ContinuousAt (fun u:ℝ=>actualPrincipalLogEdge θ (g u)) v:=H.comp F
  exact R.continuousWithinAt

theorem actual_principal_allowed_angle_uIcc(θ:Fin 4→ℝ){a b:ℝ}
    (A:a∈actualPrincipalAllowedAngles θ)(B:b∈actualPrincipalAllowedAngles θ):
    uIcc a b⊆actualPrincipalAllowedAngles θ:=by
  intro v V
  rcases mem_uIcc.mp V with H|H
  · exact ⟨A.1.trans_le H.1,H.2.trans_lt B.2⟩
  · exact ⟨B.1.trans_le H.1,H.2.trans_lt A.2⟩

attribute [local irreducible] actualPrincipalLogEdge in
set_option maxHeartbeats 700000 in
theorem actual_principal_joint_pair_rectangle(θ:Fin 4→ℝ)(t α:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ):
    (∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u)).im)-
      (∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)).im)+
      (∫v in (0:ℝ)..α,actualPrincipalRealMatter θ t v)-
      (∫v in (0:ℝ)..α,actualPrincipalRealMatter θ 0 v)=0:=by
  let z:ℂ:=0
  let w:=actualFixedAngleLogPoint α t
  have WR:w.re=t:=by simp [w,actualFixedAngleLogPoint,Complex.mul_re]
  have WI:w.im=α:=by simp [w,actualFixedAngleLogPoint,Complex.mul_im]
  have D:DifferentiableOn ℂ (actualPrincipalLogEdge θ) (Complex.Rectangle z w):=by
    intro u U
    have V:u.im∈uIcc (0:ℝ) α:=by
      rw [Complex.Rectangle,Complex.mem_reProdIm] at U
      simpa [z,WI] using U.2
    have S:actualPrincipalEdgeStrip θ u:=by
      rw [actual_principal_edge_strip_interval]
      exact actual_principal_allowed_angle_uIcc θ Z A V
    exact (actual_principal_log_edge_deriv θ u S).differentiableAt.differentiableWithinAt
  have F:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (actualPrincipalLogEdge θ) z w D
  have F0:=congrArg Complex.im F
  -- Rewrite the exact oriented horizontal and vertical paths.
  have H0:IntervalIntegrable (fun u:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u)) volume 0 t:=
    (actual_principal_matter_allowed_horizontal_continuous θ Z).intervalIntegrable _ _
  have H1:IntervalIntegrable (fun u:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)) volume 0 t:=
    (actual_principal_matter_allowed_horizontal_continuous θ A).intervalIntegrable _ _
  have V0:IntervalIntegrable (fun v:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint v 0)) volume 0 α:=
    ((actual_principal_matter_allowed_vertical_continuous θ 0).mono
      (actual_principal_allowed_angle_uIcc θ Z A)).intervalIntegrable
  have V1:IntervalIntegrable (fun v:ℝ=>actualPrincipalLogEdge θ (actualFixedAngleLogPoint v t)) volume 0 α:=
    ((actual_principal_matter_allowed_vertical_continuous θ t).mono
      (actual_principal_allowed_angle_uIcc θ Z A)).intervalIntegrable
  rw [show z.re=0 by simp [z],show z.im=0 by simp [z],WR,WI] at F0
  simp only [smul_eq_mul] at F0
  -- Use equality of every explicit straight complex log chart.
  have F1:((∫u in (0:ℝ)..t,actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u))-
    (∫u in (0:ℝ)..t,actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u))+
    Complex.I*(∫v in (0:ℝ)..α,actualPrincipalLogEdge θ (actualFixedAngleLogPoint v t))-
    Complex.I*(∫v in (0:ℝ)..α,actualPrincipalLogEdge θ (actualFixedAngleLogPoint v 0))).im=0:=by
    simpa only [actualFixedAngleLogPoint,ofReal_zero,zero_mul,add_zero,zero_add] using F0
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] at F1
  have I0:(∫u in (0:ℝ)..t,actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u)).im=
      ∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u)).im:=
    (intervalIntegral.intervalIntegral_im H0).symm
  have I1:(∫u in (0:ℝ)..t,actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)).im=
      ∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)).im:=
    (intervalIntegral.intervalIntegral_im H1).symm
  have R0:(∫v in (0:ℝ)..α,actualPrincipalLogEdge θ (actualFixedAngleLogPoint v 0)).re=
      ∫v in (0:ℝ)..α,actualPrincipalRealMatter θ 0 v:=(intervalIntegral.intervalIntegral_re V0).symm
  have R1:(∫v in (0:ℝ)..α,actualPrincipalLogEdge θ (actualFixedAngleLogPoint v t)).re=
      ∫v in (0:ℝ)..α,actualPrincipalRealMatter θ t v:=(intervalIntegral.intervalIntegral_re V1).symm
  rwa [I0,I1,R0,R1] at F1

attribute [local irreducible] actualPrincipalLogEdge in
set_option maxHeartbeats 600000 in
theorem actual_principal_joint_pair_alternate(θ:Fin 4→ℝ)(t α:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ):
    actualPrincipalJointPairPotential θ t α=
      actualFixedAngleRadialPrimitive θ 0 0 t-
        (∫u in (0:ℝ)..α,actualPrincipalRealMatter θ t u)/(2*Real.pi):=by
  have E:=actual_principal_joint_pair_rectangle θ t α Z A
  have H(a:ℝ):actualFixedAngleRadialPrimitive θ a 0 t=
      -(∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint a u)).im)/(2*Real.pi):=by
    unfold actualFixedAngleRadialPrimitive actualFixedAnglePhaseOccupancy
    simp only [sub_zero]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_neg]
  unfold actualPrincipalJointPairPotential
  rw [H α,H 0,←sub_div,←sub_div]
  have Q: -(∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint α u)).im)-
      (∫u in (0:ℝ)..α,actualPrincipalRealMatter θ 0 u)=
      -(∫u in (0:ℝ)..t,(actualPrincipalLogEdge θ (actualFixedAngleLogPoint 0 u)).im)-
      (∫u in (0:ℝ)..α,actualPrincipalRealMatter θ t u):=by linarith
  exact congrArg (fun x:ℝ=>x/(2*Real.pi)) Q

theorem actual_principal_joint_pair_radial_deriv(θ:Fin 4→ℝ)(α t:ℝ)
    (A:α∈actualPrincipalAllowedAngles θ):
    HasDerivAt (fun u=>actualPrincipalJointPairPotential θ u α)
      (actualFixedAnglePhaseOccupancy θ α t) t:=by
  unfold actualPrincipalJointPairPotential
  simpa only [sub_zero] using
    (actual_fixed_angle_radial_primitive_deriv θ α 0 ((actual_allowed_angle_strip θ 0 α).mpr A) t).sub_const
      ((∫u in (0:ℝ)..α,actualPrincipalRealMatter θ 0 u)/(2*Real.pi))

attribute [local irreducible] actualPrincipalLogEdge actualFixedAngleRadialPrimitive in
set_option maxHeartbeats 600000 in
theorem actual_principal_joint_pair_angle_deriv(θ:Fin 4→ℝ)(t α:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ):
    HasDerivAt (actualPrincipalJointPairPotential θ t) (-actualPrincipalRealMatter θ t α/(2*Real.pi)) α:=by
  have C:ContinuousOn (actualPrincipalRealMatter θ t) (actualPrincipalAllowedAngles θ):=
    Complex.continuous_re.comp_continuousOn (actual_principal_matter_allowed_vertical_continuous θ t)
  have I:IntervalIntegrable (actualPrincipalRealMatter θ t) volume 0 α:=
    (C.mono (actual_principal_allowed_angle_uIcc θ Z A)).intervalIntegrable
  have Open:IsOpen (actualPrincipalAllowedAngles θ):=isOpen_Ioo
  have At:ContinuousAt (actualPrincipalRealMatter θ t) α:=(C α A).continuousAt (Open.mem_nhds A)
  have M:StronglyMeasurableAtFilter (actualPrincipalRealMatter θ t) (𝓝 α):=
    ContinuousOn.stronglyMeasurableAtFilter Open C α A
  have R:=intervalIntegral.integral_hasDerivAt_right I M At
  have F:HasDerivAt (fun v=>actualFixedAngleRadialPrimitive θ 0 0 t-
      (∫u in (0:ℝ)..v,actualPrincipalRealMatter θ t u)/(2*Real.pi))
      (-actualPrincipalRealMatter θ t α/(2*Real.pi)) α:=by
    simpa only [neg_div] using (R.div_const (2*Real.pi)).const_sub (actualFixedAngleRadialPrimitive θ 0 0 t)
  have E:(fun v=>actualFixedAngleRadialPrimitive θ 0 0 t-
      (∫u in (0:ℝ)..v,actualPrincipalRealMatter θ t u)/(2*Real.pi))=ᶠ[𝓝 α]
        actualPrincipalJointPairPotential θ t:=by
    filter_upwards [Open.mem_nhds A] with v V
    exact (actual_principal_joint_pair_alternate θ t v Z V).symm
  exact F.congr_of_eventuallyEq E.symm

theorem actual_principal_real_matter_angle_strict(θ:Fin 4→ℝ)(t:ℝ):
    StrictMonoOn (actualPrincipalRealMatter θ t) (actualPrincipalAllowedAngles θ):=by
  intro a A b B H
  obtain ⟨E,D⟩:=actual_principal_log_secant_dissipative θ
    ((actual_allowed_angle_strip θ t a).mpr A) ((actual_allowed_angle_strip θ t b).mpr B)
  have F:actualFixedAngleLogPoint b t-actualFixedAngleLogPoint a t=((b-a:ℝ):ℂ)*I:=by
    unfold actualFixedAngleLogPoint
    push_cast
    ring
  rw [F] at E
  have R:=congrArg Complex.re E
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_add] at R
  unfold actualPrincipalRealMatter
  have P:=mul_pos D (sub_pos.mpr H)
  linarith

theorem actual_principal_joint_pair_radial_convex(θ:Fin 4→ℝ)(α:ℝ)
    (A:α∈actualPrincipalAllowedAngles θ):
    ConvexOn ℝ Set.univ (fun t=>actualPrincipalJointPairPotential θ t α):=by
  have D(t:ℝ):=actual_principal_joint_pair_radial_deriv θ α t A
  have C:Continuous (fun t=>actualPrincipalJointPairPotential θ t α):=continuous_iff_continuousAt.mpr fun t=>(D t).continuousAt
  have M:Monotone (deriv (fun t=>actualPrincipalJointPairPotential θ t α)):=by
    intro a b H
    rw [(D a).deriv,(D b).deriv]
    exact (actual_fixed_angle_phase_occupancy_strict_mono θ α ((actual_allowed_angle_strip θ 0 α).mpr A)).monotone H
  exact (M.monotoneOn _).convexOn_of_deriv convex_univ C.continuousOn
    (fun t _=>(D t).differentiableAt.differentiableWithinAt)

theorem actual_principal_joint_pair_angle_concave(θ:Fin 4→ℝ)(t:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ):
    ConcaveOn ℝ (actualPrincipalAllowedAngles θ) (actualPrincipalJointPairPotential θ t):=by
  have D(α:ℝ)(A:α∈actualPrincipalAllowedAngles θ):=actual_principal_joint_pair_angle_deriv θ t α Z A
  have C:ContinuousOn (actualPrincipalJointPairPotential θ t) (actualPrincipalAllowedAngles θ):=
    fun α A=>(D α A).continuousAt.continuousWithinAt
  have M:AntitoneOn (deriv (actualPrincipalJointPairPotential θ t)) (interior (actualPrincipalAllowedAngles θ)):=by
    intro a A b B H
    rw [(D a (interior_subset A)).deriv,(D b (interior_subset B)).deriv]
    exact div_le_div_of_nonneg_right (neg_le_neg
      ((actual_principal_real_matter_angle_strict θ t).monotoneOn (interior_subset A) (interior_subset B) H)) (by positivity)
  exact M.concaveOn_of_deriv (convex_Ioo _ _) C (fun α A=>(D α (interior_subset A)).differentiableAt.differentiableWithinAt)

#print axioms actual_principal_joint_pair_rectangle
#print axioms actual_principal_joint_pair_angle_deriv
#print axioms actual_principal_joint_pair_angle_concave
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
