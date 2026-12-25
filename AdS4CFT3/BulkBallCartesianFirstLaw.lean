import AdS4CFT3.BulkBallSphericalChange
import AdS4CFT3.BulkBallInhomogeneousBalance

/-!
# Cartesian volume of the off-center modular wedge and the local first law

The tomography variable is a true signed density on the half-space,
not the already integrated function of the disk radius. A full
change of variables, with a null cut meridian, identifies the disk
readout computed by the spherical Gauss theorem with the transform
whose injectivity was proved independently using characteristic functions.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity
open BulkBallTomography

def originSq (a b : ℝ) (P : Three) := (P 0-a)^2+(P 1-b)^2+(P 2)^2
def openUpper := {P : Three | 0<P 2}
def packPoint (P : Three) : HalfSpace := (P 0,P 1,Real.toNNReal (P 2))
def cartMeasure : Measure HalfSpace := (volume.restrict openUpper).map packPoint
def readField (f : Field) (P : HalfSpace) := f P.1 P.2.1 P.2.2
def coordField (f : Field) (P : Three) := f (P 0) (P 1) (P 2)

theorem upper_meas : MeasurableSet openUpper := isOpen_lt continuous_const (continuous_apply 2) |>.measurableSet
theorem capRegion_meas (a b R : ℝ) : MeasurableSet (capRegion a b R) := by
  have C : Continuous (originSq a b) := by unfold originSq; fun_prop
  exact upper_meas.inter (isOpen_lt C continuous_const).measurableSet
theorem pack_cont : Continuous packPoint := by unfold packPoint; fun_prop

theorem domain_ae {R : ℝ} : parameterInterior R=ᵐ[volume] Icc low (high R) := by
  exact Measure.univ_pi_Ioo_ae_eq_Icc
theorem dom_meas (R : ℝ) : MeasurableSet (parameterInterior R) :=
  MeasurableSet.univ_pi (fun _=>measurableSet_Ioo)

theorem coords_radius (a b : ℝ) (p : Three) :
    originSq a b (ballChart a b p)=(p 0)^2 := by
  unfold originSq; simp [ballChart,location]
  linear_combination (p 0)^2*unit_radial (p 1) (p 2)

theorem image_ae (a b : ℝ) {R : ℝ} (rp : 0<R) :
    ballChart a b '' parameterInterior R=ᵐ[volume] capRegion a b R := by
  have seam : ∀ᵐ P:Three ∂volume,P 1≠b := Measure.ae_eval_ne _ _ _
  filter_upwards [seam] with P hy
  change _↔_; constructor
  · rintro ⟨u,U,rfl⟩; obtain ⟨r,t,_⟩:=interior_axes.mp U
    constructor
    · change 0<u 0*cos (u 1)
      exact mul_pos r.1 (cos_pos_of_mem_Ioo ⟨by linarith [t.1,pi_pos],t.2⟩)
    · change originSq a b (ballChart a b u)<_
      rw [coords_radius]; exact pow_lt_pow_left₀ r.2 r.1.le two_ne_zero
  · intro h; exact chart_covers rp h hy

theorem wedge_change {R : ℝ} (rp : 0<R) (a b : ℝ) (f : Three→ℝ) :
    (∫P in capRegion a b R,f P)=
      ∫p in Icc low (high R),(p 0)^2*sin (p 1)*f (ballChart a b p) := by
  rw [←setIntegral_congr_set (image_ae a b rp),←setIntegral_congr_set (domain_ae (R:=R))]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (dom_meas R)
    (fun p _=>(show DifferentiableAt ℝ (ballChart a b) p from (smooth_location a b).differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
    (spherical_inj a b R)]
  apply setIntegral_congr_fun (dom_meas R); intro p P
  obtain ⟨r,t,_⟩:=interior_axes.mp P
  have H:=sin_pos_of_pos_of_lt_pi t.1 (by linarith [t.2,pi_pos])
  dsimp only []
  rw [ballJacobian,abs_of_nonneg (mul_nonneg (sq_nonneg _) H.le),smul_eq_mul]

theorem measured_volume {R : ℝ} (rp : 0<R) (a b : ℝ) (ρ : Field) (M : Measurable (readField ρ)) :
    signedBall cartMeasure (readField ρ) a b R=
      ∫P in capRegion a b R,(R^2-originSq a b P)*coordField ρ P := by
  let f:=fun P:HalfSpace=>readField ρ P*hinge (R^2) (distanceSq a b P)
  have Mf : Measurable f := M.mul (measurable_const.sub (distance_cont a b).measurable |>.max measurable_const)
  change (∫P,f P ∂(volume.restrict openUpper).map packPoint)=_
  rw [integral_map pack_cont.measurable.aemeasurable Mf.aestronglyMeasurable]
  have eval (P:Three) (h:P∈openUpper) :
      f (packPoint P)=coordField ρ P*max (R^2-originSq a b P) 0 := by
    simp [f,packPoint,readField,coordField,distanceSq,originSq,hinge,Real.coe_toNNReal _ h.le]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero upper_meas
    (s:=capRegion a b R) (by intro x hx; exact hx.1) (by
      intro x hx; rw [eval x hx.1]; have N : R^2≤originSq a b x := le_of_not_gt (fun H=>hx.2 ⟨hx.1,H⟩)
      rw [max_eq_right (by linarith),mul_zero])]
  apply setIntegral_congr_fun (capRegion_meas a b R); intro x hx
  dsimp only []
  rw [eval x hx.1,max_eq_left (by exact sub_nonneg.mpr hx.2.le),mul_comm]

theorem chart_is_cartesian (L : ℝ) (a b : ℝ) {R : ℝ} (rp : 0<R) (ρ : Field) (M : Measurable (readField ρ)) :
    diskDensityK L ρ a b R=modularSignal L cartMeasure (readField ρ) a b R := by
  unfold modularSignal diskDensityK
  rw [measured_volume rp a b ρ M,wedge_change rp]
  congr 1; apply integral_congr_ae; apply ae_of_all; intro p
  dsimp only []
  rw [coords_radius]; unfold coordField ballChart; ring

theorem support_depth : ∀ᵐ P ∂cartMeasure,0<(P.2.2:ℝ) := by
  have S : MeasurableSet {x : HalfSpace | 0<(x.2.2:ℝ)} := (isOpen_lt continuous_const (show Continuous (fun x:HalfSpace=>(x.2.2:ℝ)) by fun_prop)).measurableSet
  rw [cartMeasure,ae_map_iff pack_cont.measurable.aemeasurable S]
  filter_upwards [ae_restrict_mem upper_meas] with p h
  change 0<p 2 at h
  simpa [packPoint,Real.coe_toNNReal _ h.le] using h

theorem all_boundary_disks_iff_local_gravity {L G : ℝ} (lp : 0<L) (gp : 0<G)
    {A B C : Field} (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C) (e : Field)
    (H : ∀a b R,0<R→ContDiff ℝ 1 (metricCurrent a b R A B C))
    (GM : Measurable (geometricStress L G A B C)) (EM : Measurable (measuredStress e))
    (GI : Integrable (geometricStress L G A B C) cartMeasure) (EI : Integrable (measuredStress e) cartMeasure) :
    (∀a b R,0<R→boundaryK L G A C a b R-deltaRT L G A B C a b R=
      modularSignal L cartMeasure (measuredStress e) a b R) ↔
    ∀ᵐ P ∂cartMeasure,fgScalar L A B C P.1 P.2.1 P.2.2=16*π*G*e P.1 P.2.1 P.2.2 := by
  have W (a b R : ℝ) (h : 0<R) : boundaryK L G A C a b R-deltaRT L G A B C a b R=
      modularSignal L cartMeasure (geometricStress L G A B C) a b R := by
    rw [offcenter_gravity_balance lp gp h I J K a b (H a b R h)]
    exact chart_is_cartesian L a b h _ GM
  rw [←all_volume_balances_iff_hamiltonian lp gp B e I K cartMeasure GI EI support_depth]
  constructor <;> intro h a b R rp
  · rw [←W a b R rp]; exact h a b R rp
  · rw [W a b R rp]; exact h a b R rp

#print axioms wedge_change
#print axioms all_boundary_disks_iff_local_gravity
end AdS4CFT3.BulkBallGravity
