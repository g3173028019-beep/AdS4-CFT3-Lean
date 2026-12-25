import AdS4CFT3.DiskQESAngularStateForceLocalWeakSystem
import AdS4CFT3.DiskQESLocalScalarWeakACRepresentation
import AdS4CFT3.DiskQESLocalModalClassicalGluing

/-!
# Local physical C¹ state-force mode and genuine AC flux primitive
For arbitrary L² source moments the true modal radial
flux admits an absolutely continuous primitive. Dividing
by the positive interior Jacobi weight makes the height
slope continuous, so the actual measured height is C¹ on
each compact window. The flux equality is an actual
integral, rather than a claimed C² equation at every
point of a merely L² forcing.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

structure LocalStatePhysicalMode (q : ℕ) (F f g : ℝ→ℝ) (r s : ℝ) (v : ℝ→ℝ) : Prop where
  continuous : ContinuousOn v (Icc r s)
  measured : v=ᵐ[volume.restrict (Ioo r s)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo r s)] g
  C1 : ∀t∈Ioo r s,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t
  fluxPrimitive : ∃c:ℝ,∀t∈Ioo r s,radialWeight t*deriv v t=c+
    ∫x in r..t,(q:ℝ)^2*angularWeight x*v x-F x

theorem local_actual_state_scalar_AC_response {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (q : ℕ) (F f g : ℝ→ℝ)
    (W0 : ScalarWeakDerivativeOn r s f g)
    (W1 : ScalarWeakDerivativeOn r s (fun t=>radialWeight t*g t)
      (fun t=>(q:ℝ)^2*angularWeight t*f t-F t)):
    ∃v:ℝ→ℝ,LocalStatePhysicalMode q F f g r s v := by
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have PC:ContinuousOn radialWeight (Icc r s):=fun t T=>(jacobi_radial_weight_d (Z t T)).continuousAt.continuousWithinAt
  have PN:∀t∈Icc r s,radialWeight t≠0:=fun t T=>(div_pos (ang_pos (Z t T)) (sq_pos_of_pos (Z t T).1)).ne'
  obtain ⟨v,V⟩:=actual_scalar_weak_AC_representative RS W0
  obtain ⟨c,J⟩:=scalar_weak_primitive_absolutelyContinuousOn RS W1
  let w:=fun t=>c+∫x in r..t,(q:ℝ)^2*angularWeight x*f x-F x
  have C:ContinuousOn w (Icc r s):=by
    have X:=intervalIntegral.continuousOn_primitive_interval' W1.2.1 (a:=r) left_mem_uIcc
    rw [uIcc_of_le RS.le] at X
    exact continuousOn_const.add X
  let slope:=fun t=>w t/radialWeight t
  have SC:ContinuousOn slope (Icc r s):=C.div PC PN
  have E:g=ᵐ[volume.restrict (Ioo r s)] slope:=by
    filter_upwards [J,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T X
    change radialWeight t*g t=w t at T
    unfold slope
    apply (eq_div_iff (PN t (Ioo_subset_Icc_self X))).mpr
    rw [mul_comm]
    exact T
  have D:∀t∈Ioo r s,HasDerivAt v (slope t) t:=V.derivative slope SC E
  have Vd:deriv v=ᵐ[volume.restrict (Ioo r s)] g:=by
    filter_upwards [E,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T X
    exact (D t X).deriv.trans T.symm
  refine ⟨v,⟨V.continuous,V.measured,Vd,?_,?_⟩⟩
  · intro t T
    refine ⟨(D t T).differentiableAt,?_⟩
    have C1:ContinuousAt slope t:=SC.continuousAt (Icc_mem_nhds T.1 T.2)
    apply C1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (D x X).deriv
  · refine ⟨c,?_⟩
    intro t T
    rw [(D t T).deriv]
    have A0:radialWeight t*slope t=w t:=by unfold slope;field_simp [PN t (Ioo_subset_Icc_self T)]
    rw [A0]
    unfold w
    congr 1
    rw [intervalIntegral.integral_of_le T.1.le,intervalIntegral.integral_of_le T.1.le]
    apply integral_congr_ae
    have E0:(Ioc r t)⊆Ioo r s:=fun x X=>⟨X.1,X.2.trans_lt T.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono E0 le_rfl) V.measured] with x X
    rw [X]

theorem actual_state_force_local_AC_mode {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (q : ℕ) (β : ℝ)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃v:ℝ→ℝ,LocalStatePhysicalMode q (weakPointwiseCosMoment F q β)
      (weakPointwiseCosMoment z q β) (weakPointwiseCosMoment (weakUnweightedR u.1) q β) r s v := by
  dsimp only
  let u:=periodicHeightForce H P F
  exact local_actual_state_scalar_AC_response R RS S q _ _ _
    (actual_local_weak_height_mode_system H (periodic_gradient_closure_le H P u.2) q β R RS S)
    (actual_state_force_local_weak_flux H P F q β R RS S)

#print axioms actual_state_force_local_AC_mode
end AdS4CFT3.DiskQES.Angular
