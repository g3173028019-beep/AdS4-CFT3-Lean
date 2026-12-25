import AdS4CFT3.HydroSpectralGlobalRNWave

/-!
# Uniform high-frequency estimate on the full closed incoming half-plane

The nested horizon inverse can be integrated once *before* taking norms.
For a unit principal radial coefficient, 2sG[W](u) is exactly the
difference of a tail primitive and the incoming flux. Both terms are
bounded by (1−u)||W|| uniformly for Re s≥0. Unlike an oscillatory
estimate on a selected ray, this also controls large complex frequencies
on the semicircle and does not require W to be differentiable.
-/
noncomputable section
set_option maxHeartbeats 550000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

theorem collapsed_green {a u : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (W : X) (hu : u∈Icc (0:ℝ) 1) :
    2*s*Kernel.V a s 1 W u=prim W u-Kernel.flux a s W u := by
  let G:=fun u:ℝ=>2*s*Kernel.V a s 1 W u+Kernel.flux a s W u-prim W u
  have D (x : ℝ) (h : x∈Ico (0:ℝ) 1) : HasDerivAt G 0 x := by
    apply ((((Kernel.VD ha hs (1:X) W h).const_mul (2*s)).fun_add
      (Kernel.fluxD ha hs W h)).fun_sub (primD W x)).congr_deriv
    rw [Kernel.q_eq _ _ _ ⟨h.1,h.2.le⟩]
    change 2*s*(-(1*Kernel.flux a s W x/(Planar.f a x:ℂ)))+
      (2*s/(Planar.f a x:ℂ)*Kernel.flux a s W x-DC.lift W x)-(-DC.lift W x)=0
    ring
  have v := ((Kernel.VC ha hs (1:X) W).tendsto 1).mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have p := (primD W 1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  rw [show Kernel.V a s 1 W 1=0 by simp [Kernel.V] ] at v
  rw [show prim W 1=0 by simp [prim] ] at p
  have L : Tendsto G (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [G,mul_zero,add_zero,sub_self] using ((v.const_mul (2*s)).add (terminal_flux ha hs W)).sub p
  rcases hu.2.eq_or_lt with e|e
  · subst u; simp [Kernel.V,Kernel.flux,Kernel.tail,prim]
  · have z := constant_zero D L ⟨hu.1,e⟩
    unfold G at z; linear_combination z

theorem primitive_bound (W : X) {u : ℝ} (h : u∈Icc (0:ℝ) 1) :
    ‖prim W u‖≤‖W‖*(1-u) := by
  have t := intervalIntegral.norm_integral_le_of_norm_le_const (f:=DC.lift W) (C:=‖W‖) (a:=u) (b:=1)
    (fun v _=>DC.lift_bound W v)
  simpa only [prim,abs_of_nonneg (sub_nonneg.mpr h.2)] using t

theorem frequency_green {a u : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0)
    (W : X) (hu : u∈Icc (0:ℝ) 1) :
    ‖Kernel.V a s 1 W u‖≤‖W‖*(1-u)/‖s‖ := by
  rcases hu.2.eq_or_lt with e|e
  · subst u; simp [Kernel.V]
  · have id := congrArg norm (collapsed_green ha hs W hu)
    simp only [norm_mul,Complex.norm_ofNat] at id
    have b := (norm_sub_le (prim W u) (Kernel.flux a s W u)).trans
      (add_le_add (primitive_bound W hu) (Kernel.fluxB ha hs W ⟨hu.1,e⟩))
    apply (le_div_iff₀ (norm_pos_iff.mpr sn)).mpr
    nlinarith only [id,b]

theorem high_frequency_norm {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0)
    (W : X) : ‖green ha hs 1 W‖≤‖W‖/‖s‖ := by
  have dn := norm_pos_iff.mpr sn
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg W) dn.le)
  intro Y
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg (norm_nonneg _) dn.le) (norm_nonneg _))).mpr
  intro u; change ‖Kernel.V a s 1 (W*Y) u‖ ≤ _
  apply (frequency_green ha hs sn (W*Y) u.property).trans
  rw [div_mul_eq_mul_div,(div_le_div_iff_of_pos_right dn)]
  calc ‖W*Y‖*(1-(u:ℝ))≤‖W*Y‖ := mul_le_of_le_one_right (norm_nonneg _) (by linarith [u.property.1])
       _ ≤ _ := norm_mul_le _ _

theorem field_displacement {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0)
    (W : X) : ‖radial ha hs W-1‖≤(‖W‖/‖s‖)*‖radial ha hs W‖ := by
  have e := initial_inverse ha hs (1:X) W 1
  change radial ha hs W-green ha hs 1 W (radial ha hs W)=1 at e
  have z : radial ha hs W-1=green ha hs 1 W (radial ha hs W) := by
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))
  rw [z]
  exact ((green ha hs 1 W).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (high_frequency_norm ha hs sn W) (norm_nonneg _))

theorem high_frequency_field {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X)
    (large : 2*‖W‖<‖s‖) :
    ‖radial ha hs W‖≤2 ∧ ‖radial ha hs W-1‖≤2*‖W‖/‖s‖ := by
  have dn : 0<‖s‖ := lt_of_le_of_lt (by positivity) large
  have d := field_displacement ha hs (norm_pos_iff.mp dn) W
  have small : ‖W‖/‖s‖≤1/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [div_mul_eq_mul_div,div_le_one dn]; linarith)
  have one : ‖(1:X)‖=1 := norm_one
  have L := norm_add_le (radial ha hs W-1) (1:X)
  rw [sub_add_cancel,one] at L
  have b : ‖radial ha hs W‖≤2 := by
    linarith only [L,d,mul_le_mul_of_nonneg_right small (norm_nonneg (radial ha hs W))]
  exact ⟨b,d.trans (by simpa only [div_mul_eq_mul_div,mul_comm (‖W‖) 2] using
    mul_le_mul_of_nonneg_left b (div_nonneg (norm_nonneg W) dn.le))⟩

theorem ultraviolet_traces {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X)
    (large : 2*‖W‖<‖s‖) :
    ‖field ha hs W 0-1‖≤2*‖W‖/‖s‖ ∧ ‖current ha hs W 0‖≤2*‖W‖ := by
  obtain ⟨N,D⟩ := high_frequency_field ha hs W large
  constructor
  · rw [←radial_field ha hs W (u:=0) (by norm_num)]
    exact (DC.lift_bound (radial ha hs W-1) 0).trans D
  · rw [current,norm_neg]
    have b := Kernel.fluxB ha hs (W*radial ha hs W) (u:=0) (by norm_num)
    rw [sub_zero,mul_one] at b
    exact b.trans ((norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left N (norm_nonneg W)).trans_eq (mul_comm _ _)))

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
