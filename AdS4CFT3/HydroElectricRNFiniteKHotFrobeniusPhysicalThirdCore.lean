import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusLocalThird
import AdS4CFT3.HydroElectricRNFiniteKHotAxialThirdRegular
/-!
# Global third derivative from a true regular EF branch near the hot horizon
The C²/third-jet causal comparison is replaced here by
the actual convergent analytic horizon solution, so the
argument also applies at the damped quasinormal roots.
Away from the horizon the nonsingular ODE identifies both
higher derivatives uniquely. Their continuous near-horizon
values are those of the analytic local solution, not an
extra imposed boundary derivative.
-/
noncomputable section
set_option maxHeartbeats 190000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat

def continuedLightSecond (a K c:ℝ) (s H:ℂ) (y q:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then horizonSecondReal a K c s H 0 else axialLightAccel a K c s y q x

def continuedLightThird (a K c:ℝ) (s H:ℂ) (y q z:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then horizonThirdReal a K c s H 0 else axialThirdRaw a K c s y q z x

lemma actual_continued_light_second {a K c r:ℝ} (ha:0≤a) (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {Y D:ℝ→ℂ} (B:RegularEF a K c s Y D)
    (L:EqOn (lightSlopeOf D) (horizonSlopeReal a K c s H) (Icc 0 r)):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=continuedLightSecond a K c s H y q
    ContinuousOn z (Icc 0 1)∧
      (∀x∈Ioo (0:ℝ) 1,HasDerivAt q (z x) x)∧
      EqOn z (horizonSecondReal a K c s H) (Ioo 0 r):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=continuedLightSecond a K c s H y q
  have Yc:=axial_light_fieldC B
  have Qc:=axial_light_slopeC B
  have Dq:∀x∈Ioo (0:ℝ) 1,HasDerivAt q (z x) x:=by
    intro x X
    unfold z continuedLightSecond
    rw [if_neg X.1.ne']
    exact axial_light_slopeD ha hot B X
  have ZL:EqOn z (horizonSecondReal a K c s H) (Ioo 0 r):=by
    intro x X
    have P:=Dq x ⟨X.1,X.2.trans R1⟩
    have Q:HasDerivAt (horizonSlopeReal a K c s H) (horizonSecondReal a K c s H x) x:=
      (horizon_field_real_derivatives hot S R (Ioo_subset_Icc_self X)).2
    have E:q=ᶠ[𝓝 x] horizonSlopeReal a K c s H:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
      exact L (Ioo_subset_Icc_self V)
    exact (P.congr_of_eventuallyEq E.symm).unique Q
  have C:ContinuousOn (axialLightAccel a K c s y q) (Ioc 0 1):=by
    unfold axialLightAccel
    have Bc:Continuous (lightB a s):=by unfold lightB fp;fun_prop
    exact (((loadA_C a K c).continuousOn.mul (Yc.mono Ioc_subset_Icc_self)).sub
      (Bc.continuousOn.mul (Qc.mono Ioc_subset_Icc_self))).div
      (fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt)
      (fun x X=>p_nonzero ha hot X)
  have T0:ContinuousAt (horizonSecondReal a K c s H) 0:=
    (horizon_second_real_derivative hot S R ⟨le_rfl,R0.le⟩).continuousAt
  have T:Tendsto (axialLightAccel a K c s y q) (𝓝[>] (0:ℝ))
      (𝓝 (horizonSecondReal a K c s H 0)):=by
    apply (T0.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds R0)] with x X XR
    change 0<x at X
    have Z:=ZL ⟨X,XR⟩
    simpa only [z,continuedLightSecond,if_neg (ne_of_gt X)] using Z.symm
  exact ⟨light_fill_continuous C T,Dq,ZL⟩

lemma actual_continued_light_third {a K c r:ℝ} (ha:0≤a) (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {Y D:ℝ→ℂ} (B:RegularEF a K c s Y D)
    (L:EqOn (lightSlopeOf D) (horizonSlopeReal a K c s H) (Icc 0 r)):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=continuedLightSecond a K c s H y q
    let w:=continuedLightThird a K c s H y q z
    ContinuousOn z (Icc 0 1)∧ContinuousOn w (Icc 0 1)∧
      (∀x∈Ioo (0:ℝ) 1,HasDerivAt q (z x) x)∧
      (∀x∈Ioo (0:ℝ) 1,HasDerivAt z (w x) x):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=continuedLightSecond a K c s H y q
  let w:=continuedLightThird a K c s H y q z
  obtain ⟨Zc,Qd,ZL⟩:=actual_continued_light_second ha hot S R0 R1 R B L
  have Yc:=axial_light_fieldC B
  have Qc:=axial_light_slopeC B
  have Wd:∀x∈Ioo (0:ℝ) 1,HasDerivAt z (w x) x:=by
    intro x X
    unfold w continuedLightThird
    rw [if_neg X.1.ne']
    apply axial_third_raw_derivative ha hot X (axial_light_fieldD B X) (Qd x X) ?_ ?_
    · filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
      exact if_neg V.1.ne'
    · change (p a x:ℂ)*z x+lightB a s x*q x=loadA a K c x*y x
      unfold z continuedLightSecond
      rw [if_neg X.1.ne']
      exact axial_light_accel_eq ha hot X
  have WL:EqOn w (horizonThirdReal a K c s H) (Ioo 0 r):=by
    intro x X
    have P:=Wd x ⟨X.1,X.2.trans R1⟩
    have Q:=horizon_second_real_derivative (H:=H) hot S R (Ioo_subset_Icc_self X)
    have E:z=ᶠ[𝓝 x] horizonSecondReal a K c s H:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
      exact ZL V
    exact (P.congr_of_eventuallyEq E.symm).unique Q
  have Wc:ContinuousOn (axialThirdRaw a K c s y q z) (Ioc 0 1):=by
    have Pdd:ContinuousOn (lightPdd a) (Icc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
    have G:ContinuousOn (axialThirdSource a K c y q) (Icc 0 1):=
      ((loadAD_C a c).continuousOn.mul Yc).add
        (((loadA_C a K c).continuousOn.sub Pdd).mul Qc)
    have C:ContinuousOn (higherB a s 1) (Ioc 0 1):=by unfold higherB lightB fp;fun_prop
    unfold axialThirdRaw
    exact ((G.mono Ioc_subset_Icc_self).sub (C.mul (Zc.mono Ioc_subset_Icc_self))).div
      (fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt) (fun x X=>p_nonzero ha hot X)
  have T0:ContinuousOn (horizonThirdReal a K c s H) (Icc 0 r):=
    horizon_third_real_continuousOn hot S R
  have N:Icc (0:ℝ) r∈𝓝[>] (0:ℝ):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds R0)] with x X XR
    exact ⟨X.le,XR.le⟩
  have T:Tendsto (axialThirdRaw a K c s y q z) (𝓝[>] (0:ℝ))
      (𝓝 (horizonThirdReal a K c s H 0)):=by
    apply ((T0 0 ⟨le_rfl,R0.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr N))).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds R0)] with x X XR
    change 0<x at X
    have W:=WL ⟨X,XR⟩
    simpa only [w,continuedLightThird,if_neg (ne_of_gt X)] using W.symm
  exact ⟨Zc,light_fill_continuous Wc T,Qd,Wd⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
