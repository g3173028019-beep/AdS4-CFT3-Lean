import AdS4CFT3.HydroIngoingResolvent
import AdS4CFT3.HorizonRNLinearGreen

/-!
# Exponential Volterra estimates for arbitrary RN radial potentials

The earlier operator estimate used the total sup norm, costing a full
unit of radial length and requiring a small potential. The incoming
kernel samples only radii v≥u. Localizing its bound to that suffix gives
one power of an arbitrary positive exponential weight λ in the inverse.
The estimates are uniform for all Laplace frequencies Re s≥0.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN


/-- Arbitrary gain or attenuation along the *compact radial interval*. -/
def scale (l : ℝ) (Y : X) : X := ew l*Y

theorem lift_scaled (l : ℝ) (Y : X) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    DC.lift (scale l Y) v=((Real.exp (l*v):ℝ):ℂ)*DC.lift Y v := by
  unfold scale ew DC.lift
  change ((Real.exp (l*(DC.clip v:ℝ)):ℝ):ℂ)*Y (DC.clip v)=_
  rw [DC.clip_val hv]

theorem scale_cancel (l : ℝ) (Y : X) : scale (-l) (scale l Y)=Y := by
  ext u
  change ((Real.exp (-l*(u:ℝ)):ℝ):ℂ)*(((Real.exp (l*(u:ℝ)):ℝ):ℂ)*Y u)=Y u
  rw [←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,show -l*(u:ℝ)+l*(u:ℝ)=0 by ring]
  simp

/-- The key strengthening of the unweighted horizon estimate: the norm
of the integrand is only needed from the current radius to the horizon.
This is the triangular, or Volterra, direction. -/
theorem suffix_flux {a u C : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (F : X)
    (hu : u∈Ico (0:ℝ) 1) (cp : 0≤C)
    (bound : ∀ v∈Icc u 1, ‖DC.lift F v‖≤C) :
    ‖Hor.RN.Kernel.flux a s F u‖≤C*(1-u) := by
  unfold Hor.RN.Kernel.flux Hor.RN.Kernel.tail; rw [←intervalIntegral.integral_const_mul]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=1)
    (f:=fun v => Hor.RN.Kernel.up a s u*Hor.RN.Kernel.g a s F v) (C:=C) (fun v hv => by
      have vv := uIoc_subset_uIcc hv
      rw [uIcc_of_le hu.2.le] at vv
      by_cases endp : v=1
      · simp [endp,Hor.RN.Kernel.g,Hor.RN.Kernel.atom,cp]
      · have h : v∈Ico (0:ℝ) 1 := ⟨hu.1.trans vv.1,lt_of_le_of_ne vv.2 endp⟩
        rw [Hor.RN.Kernel.g,←mul_assoc,Hor.RN.Kernel.prod,norm_mul,ComplexMode.ext,if_pos h,Hor.RN.Kernel.atom,if_neg endp]
        exact (mul_le_mul_of_nonneg_right (Hor.RN.Kernel.ex_le hs
          (sub_nonneg.mpr (ComplexMode.depth_mono ha hu h vv.1))) (norm_nonneg _)).trans
            (by simpa using bound v vv))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hu.2.le)] using b

theorem suffix_slope {a u C : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D F : X)
    (hu : u∈Icc (0:ℝ) 1) (cp : 0≤C)
    (bound : ∀ v∈Icc u 1, ‖DC.lift F v‖≤C) :
    ‖Hor.RN.Kernel.q a s D F u‖≤Hor.RN.Kernel.cost a D*C := by
  rw [Hor.RN.Kernel.q_eq s D F hu]
  rcases hu.2.eq_or_lt with e|e
  · rw [e,Planar.f1]; simp only [Complex.ofReal_zero,div_zero,norm_zero]
    exact mul_nonneg (Hor.RN.Kernel.cost_non ha D) cp
  · have fp := Planar.positive ha hu.1 e
    have flux := suffix_flux ha hs F ⟨hu.1,e⟩ cp bound
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg fp.le]
    apply (div_le_iff₀ fp).mpr
    calc ‖DC.lift D u‖*‖Hor.RN.Kernel.flux a s F u‖ ≤ ‖D‖*(C*(1-u)) :=
           mul_le_mul (DC.lift_bound D u) flux (norm_nonneg _) (norm_nonneg _)
         _ = (Hor.RN.Kernel.cost a D*C)*(ComplexMode.slope a*(1-u)) := by
           unfold Hor.RN.Kernel.cost; field_simp [(ComplexMode.slope_pos ha).ne']
         _ ≤ _ := mul_le_mul_of_nonneg_left (ComplexMode.lowerf ha ⟨hu.1,e⟩)
           (mul_nonneg (Hor.RN.Kernel.cost_non ha D) cp)

theorem attenuated_force {a u l : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (D W Y : X) (lp : 0≤l) (hu : u∈Icc (0:ℝ) 1) :
    ‖Hor.RN.Kernel.q a s D (W*scale (-l) Y) u‖ ≤
      (Hor.RN.Kernel.cost a D*‖W‖*‖Y‖)*Real.exp (-l*u) := by
  rw [show (Hor.RN.Kernel.cost a D*‖W‖*‖Y‖)*Real.exp (-l*u)=
      Hor.RN.Kernel.cost a D*(‖W‖*(Real.exp (-l*u)*‖Y‖)) by ring]
  apply suffix_slope ha hs D _ hu (by positivity)
  intro v hv
  have gv : v∈Icc (0:ℝ) 1 := ⟨hu.1.trans hv.1,hv.2⟩
  change ‖DC.lift W v*DC.lift (scale (-l) Y) v‖ ≤ _
  rw [lift_scaled _ _ gv,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have e : Real.exp (-l*v)≤Real.exp (-l*u) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hv.1 (neg_nonpos.mpr lp))
  exact mul_le_mul (DC.lift_bound W _) (mul_le_mul e (DC.lift_bound Y _)
    (norm_nonneg _) (Real.exp_pos _).le) (by positivity) (norm_nonneg _)

private theorem exp_integral {u l : ℝ} (lp : 0<l) :
    (∫ v in u..1, Real.exp (-l*v))=(Real.exp (-l*u)-Real.exp (-l*1))/l := by
  have D (v : ℝ) : HasDerivAt (fun x:ℝ => -Real.exp (-l*x)/l) (Real.exp (-l*v)) v := by
    apply ((((hasDerivAt_id' v).const_mul (-l)).exp.neg.div_const l)).congr_deriv
    field_simp [lp.ne']
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (fun v _=>D v)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
  exact z.trans (by ring)

/-- The normalized integral operator gains an actual 1/λ, uniformly over
all real frequencies, and without cutting off the horizon. -/
theorem exponential_green {a u l : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (D W Y : X) (lp : 0<l) (hu : u∈Icc (0:ℝ) 1) :
    ‖Hor.RN.Kernel.V a s D (W*scale (-l) Y) u‖≤
      (Hor.RN.Kernel.cost a D*‖W‖*‖Y‖)*Real.exp (-l*u)/l := by
  let C := Hor.RN.Kernel.cost a D*‖W‖*‖Y‖
  have Cn : 0≤C := mul_nonneg (mul_nonneg (Hor.RN.Kernel.cost_non ha D) (norm_nonneg _)) (norm_nonneg _)
  have hc : Continuous (fun v:ℝ => C*Real.exp (-l*v)) := by fun_prop
  have bb := intervalIntegral.integral_mono_on hu.2
    ((Hor.RN.Kernel.qi ha hs D (W*scale (-l) Y) u 1).norm) (hc.intervalIntegrable ..)
    (fun v hv => attenuated_force ha hs D W Y lp.le ⟨hu.1.trans hv.1,hv.2⟩)
  apply ((intervalIntegral.norm_integral_le_integral_norm hu.2).trans bb).trans
  rw [intervalIntegral.integral_const_mul,exp_integral lp]
  change C*((Real.exp (-l*u)-Real.exp (-l*1))/l)≤C*Real.exp (-l*u)/l
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ Cn
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) lp.le

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
