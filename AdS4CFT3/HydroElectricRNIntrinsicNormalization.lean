import AdS4CFT3.HydroElectricRNIntrinsicWave
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Field normalization and absence of near-boundary zeros directly from the ODE

The causal energy estimate controls the current by the sup norm of the
field. Integrating J′−2sY′=VY removes the singular horizon coefficient
*exactly*. Taking a maximum then bounds the entire normalized field and
proves its uniform convergence to 1 with increasing complex frequency.
No existence theorem or Volterra small-potential assumption is required.
-/
noncomputable section
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic

theorem exp_taper_constant {X H u : ℝ} (xp : 0≤X) (hp : 0≤H) (up : 0≤u)
    (q : X^2≤2*H^2*(Real.exp (2*(1-u))-1)) : X≤(2+Real.exp 2)*H := by
  have e:Real.exp (2*(1-u))≤Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have c:2*(Real.exp (2*(1-u))-1)≤(2+Real.exp 2)^2 := by nlinarith [sq_nonneg (Real.exp 2),Real.exp_pos 2]
  apply (sq_le_sq₀ xp (mul_nonneg (by positivity) hp)).mp
  calc X^2≤2*H^2*(Real.exp (2*(1-u))-1) := q
       _=2*(Real.exp (2*(1-u))-1)*H^2 := by ring
       _≤(2+Real.exp 2)^2*H^2 := mul_le_mul_of_nonneg_right c (sq_nonneg _)
       _=_ := by ring

/-- The primitive is finite on [u,1] because V and Y are continuous;
no integral of the divergent tortoise coordinate occurs. -/
theorem integrated_ef {a k m : ℝ} {s : ℂ} {Y J : ℝ→ℂ} (W : IsWave a k m s Y J)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    2*s*(Y u-1)=J u+∫x in u..1,Radial.val (Radial.drive a k m) x*Y x := by
  let F:=fun x:ℝ=>J x-2*s*Y x; let V:=Radial.val (Radial.drive a k m)
  have inc:Icc u 1⊆Icc (0:ℝ) 1 := Icc_subset_Icc_left hu.1
  have C:ContinuousOn F (Icc u 1) := (W.currentC.sub (continuousOn_const.mul W.fieldC)).mono inc
  have D (x:ℝ) (h:x∈Ioo u 1) : HasDerivAt F (V x*Y x) x := by
    have H:x∈Ioo (0:ℝ) 1 := ⟨hu.1.trans_lt h.1,h.2⟩
    apply ((W.currentD x H).fun_sub ((W.fieldD x H).const_mul (2*s))).congr_deriv
    unfold V; ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2 C D
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hu.2]; exact ((Radial.valContinuous _).continuousOn.mul W.fieldC).mono inc))
  change (∫x in u..1,V x*Y x)=J 1-2*s*Y 1-(J u-2*s*Y u) at E
  rw [W.fieldHorizon,W.currentHorizon] at E
  change _=J u+∫x in u..1,V x*Y x; rw [E]; ring

theorem current_envelope {a k m : ℝ} {s : ℂ} {Y J : ℝ→ℂ} (W : IsWave a k m s Y J)
    (ha : a<3) (sp : 0≤s.re) {H : ℝ} (hp : 0≤H)
    (B : ∀x∈Icc (0:ℝ) 1,‖Radial.val (Radial.drive a k m) x*Y x‖≤H)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : ‖J u‖≤(2+Real.exp 2)*H := by
  apply exp_taper_constant (norm_nonneg _) hp hu.1
  apply Energy.backward_bound (sCoeff:=fun _=>s) (g:=fun _=>0) (f:=lapse a)
    (b:=fun x=>Radial.val (Radial.drive a k m) x*Y x) hp W.currentC W.currentHorizon
    (fun x h=>lapse_positive ha h) (fun _ _=>sp) (fun _ _=>by norm_num)
    (fun x h=>(B x ⟨h.1.le,h.2.le⟩).trans (by linarith)) _ hu
  intro x h; simpa only [zero_mul,sub_zero] using W.currentD x h

/-- Constants depend only on the fixed RN potential. The field is
bounded away from zero throughout the radial interval at high |s|. -/
theorem normalization {a : ℝ} (ha : a<3) (k m : ℝ) :
    ∃B≥0,∀(s:ℂ) (Y J:ℝ→ℂ),0≤s.re → B<‖s‖ → IsWave a k m s Y J →
      ∀u∈Icc (0:ℝ) 1, ‖Y u‖≤2 ∧ 2*‖s‖*‖Y u-1‖≤B := by
  let V:=Radial.val (Radial.drive a k m)
  obtain ⟨A,H⟩:=isCompact_Icc.exists_bound_of_continuousOn ((Radial.valContinuous (Radial.drive a k m)).continuousOn (s:=Icc (0:ℝ) 1))
  let L:=max 0 A; let C:=(3+Real.exp 2)*L
  have cp:0≤C := mul_nonneg (by positivity) (le_max_left ..)
  refine ⟨2*C,by positivity,?_⟩; intro s Y J sp lg W
  obtain ⟨z,hz,maxY⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) W.fieldC.norm
  let M:=‖Y z‖; have mp:0≤M := norm_nonneg _
  have bound (x:ℝ) (h:x∈Icc (0:ℝ) 1):‖V x*Y x‖≤L*M := by
    rw [norm_mul]; exact mul_le_mul ((H x h).trans (le_max_right ..)) (maxY h) (norm_nonneg _) (le_max_left ..)
  have en (u:ℝ) (hu:u∈Icc (0:ℝ) 1) : 2*‖s‖*‖Y u-1‖≤C*M := by
    have ji:=current_envelope W ha sp (mul_nonneg (le_max_left ..) mp) bound hu
    have ii:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=1) (C:=L*M) (f:=fun x:ℝ=>V x*Y x)
      (fun x h=>bound x ⟨hu.1.trans ((uIcc_of_le hu.2 ▸ uIoc_subset_uIcc h).1),((uIcc_of_le hu.2 ▸ uIoc_subset_uIcc h).2)⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)] at ii
    have intb:‖∫x in u..1,V x*Y x‖≤L*M := ii.trans (mul_le_of_le_one_right (mul_nonneg (le_max_left ..) mp) (sub_le_self _ hu.1))
    have d:=congrArg norm (integrated_ef W hu); rw [norm_mul,norm_mul,Complex.norm_ofNat] at d
    rw [d]; exact (norm_add_le ..).trans ((add_le_add ji intb).trans_eq (by unfold C; ring))
  have s0:0<‖s‖ := lt_of_le_of_lt (by positivity) lg
  have small: M≤2 := by
    have t:=en z hz
    have tr:=norm_add_le (Y z-1) (1:ℂ); rw [sub_add_cancel,norm_one] at tr
    have weak:2*‖s‖*(M-1)≤C*M := (mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith only [tr]) (by positivity)).trans t
    apply le_of_mul_le_mul_left (a:=‖s‖) _ s0
    nlinarith only [weak,mul_nonneg (show 0≤‖s‖-C by linarith) mp]
  intro u hu; exact ⟨(maxY hu).trans small,(en u hu).trans (by nlinarith [mul_le_mul_of_nonneg_left small cp])⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
