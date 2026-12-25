import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondLimit
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEndpointDerivatives
import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonSecondActual
/-!
# Genuine extremal regular second master derivative

The actual compact Y'' limit is transported to the original
inverse-radius master equation. The exact old filledAccel
definition at a=3 therefore extends continuously for every
strong extremal Regular solution, not only the constructed
integral family. Its derivative value at the horizon is the
true indicial second derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma ext_loadSlope_eq {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):
    extVD K c 0=lightLoadSlope 3 K c:=by
  have n:(denom K c 1)≠0:=
    let H:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
    (H.1.trans_le H.2).ne'
  have H:=potential_differentiable (a:=3) n
  have R:HasDerivAt lightReverse (-1) 0:=reverseD 0
  have Z:lightReverse 0=1:=by simp [lightReverse]
  rw [←Z] at H
  have h:=H.comp 0 R
  have D:HasDerivAt (loadP 3 K c) (lightLoadSlope 3 K c) 0:=by
    apply h.ofReal_comp.congr_deriv
    unfold lightLoadSlope
    rw [Z];push_cast;ring
  exact (ext_VD K0 rt (by norm_num)).unique D

lemma ext_regularLight_slope_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (A:Polar.Regular 3 K c s Y D)
    {x:ℝ} (X:x∈Ioo 0 1):
    extLightSlope K c s (regularLight Y) x=regularLightSlope D x:=by
  unfold extLightSlope
  rw [←regularJ_eq_inner K0 rt S A X,regularJ]
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)]

lemma ext_regularLight_Z_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (A:Polar.Regular 3 K c s Y D)
    {u:ℝ} (U:u∈Ioo 0 1):
    extZ K c s (regularLight Y) (1-u)=masterAccel 3 K c s Y D u:=by
  have X:1-u∈Ioo (0:ℝ) 1:=reverse_chart_open U
  unfold extZ extF extPD extP masterAccel
  rw [ext_regularLight_slope_eq K0 rt S A X,ext_reverse_radial]
  unfold regularLight regularLightSlope loadP
  rw [compactExtend_eq _ ⟨X.1.le,X.2.le⟩,show 1-(1-u)=u by ring]
  ring

lemma ext_secondValue_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    extSecondValue K c s (Y 1)=lightSecondValue 3 K c s Y D:=by
  have E:=(arbitrary_extremal_indicial K0 rt S s0 A).1
  unfold extSecondValue lightSecondValue
  rw [ext_loadSlope_eq K0 rt,E]
  have p2:extPDD 0=(fppRN 3 1:ℂ):=by norm_num [extPDD,fppRN]
  rw [p2]
  have h:tipK 3=0:=by norm_num [tipK]
  rw [h];push_cast
  ring

theorem ext_master_horizon_second_limit {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    Tendsto (masterAccel 3 K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (lightSecondValue 3 K c s Y D)):=by
  have J:=arbitrary_regular_single K0 rt S s0 A
  have T:=(ext_second_limit K0 rt S s0 J).comp distance_tip
  rw [ext_secondValue_eq K0 rt S s0 A] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  exact ext_regularLight_Z_eq K0 rt S A U

lemma ext_masterAccel_actual {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (R:Polar.Regular 3 K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (masterAccel 3 K c s Y D u) u:=by
  obtain ⟨Z,_,d,E⟩:=R.equation u U
  have n:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply d.congr_deriv
  unfold masterAccel
  apply (eq_div_iff n).mpr
  linear_combination (norm:=ring) E

theorem ext_regular_second {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:Polar.Regular 3 K c s Y D):
    RegularSecond 3 K c s Y D (filledAccel 3 K c s Y D):=by
  refine ⟨R,?_,?_⟩
  · have C:ContinuousOn (masterAccel 3 K c s Y D) (Ico 0 1):=by
      have P:ContinuousOn (fun u=>(potential 3 K c u:ℂ)) (Ico 0 1):=by
        intro u U
        have n:(denom K c u)≠0:=
          let h:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1,U.2.le⟩
          (h.1.trans_le h.2).ne'
        exact (potential_differentiable (a:=3) n).ofReal_comp.continuousAt.continuousWithinAt
      have fC:ContinuousOn (fun u=>(f 3 u:ℂ)) (Ico 0 1):=
        fun u U=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
      have fpC:ContinuousOn (fun u=>(fp 3 u:ℂ)) (Ico 0 1):=
        fun u U=>(fppRN_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
      exact ((P.mul (R.fieldC.mono Ico_subset_Icc_self)).sub
        ((fpC.sub continuousOn_const).mul (R.slopeC.mono Ico_subset_Icc_self))).div fC
          (fun u U=>ofReal_ne_zero.mpr (ext_f_pos U).ne')
    intro u U
    rcases U.2.eq_or_lt with e|e
    · subst u
      have H:=ext_master_horizon_second_limit K0 rt S s0 R
      have Z:ContinuousWithinAt (filledAccel 3 K c s Y D) (Iic 1) 1:=by
        apply continuousWithinAt_Iio_iff_Iic.mp
        change Tendsto (filledAccel 3 K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (filledAccel 3 K c s Y D 1))
        rw [filledAccel,if_pos rfl]
        apply H.congr'
        filter_upwards [self_mem_nhdsWithin] with x (X:x<1)
        exact (if_neg X.ne).symm
      exact Z.mono Icc_subset_Iic_self
    · have N:Ico (0:ℝ) 1∈𝓝[Icc 0 1] u:=by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e),self_mem_nhdsWithin] with x X Y
        exact ⟨Y.1,X⟩
      have E:filledAccel 3 K c s Y D=ᶠ[𝓝[Icc 0 1]u] masterAccel 3 K c s Y D:=by
        filter_upwards [N] with x X
        exact if_neg X.2.ne
      exact (C u ⟨U.1,e⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq E (if_neg e.ne)
  · intro u U
    rw [filledAccel,if_neg U.2.ne]
    exact ext_masterAccel_actual R U

theorem ext_second_actual_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:Polar.Regular 3 K c s Y D):
    HasDerivWithinAt D (lightSecondValue 3 K c s Y D) (Iic 1) 1:=by
  have A:=ext_regular_second K0 rt S s0 R
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(A.accelD x X).differentiableAt.differentiableWithinAt)
    ((R.slopeC 1 (by norm_num)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
  have T:=end_right A.accelC
  rw [filledAccel,if_pos rfl] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
  exact (A.accelD x X).deriv.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
