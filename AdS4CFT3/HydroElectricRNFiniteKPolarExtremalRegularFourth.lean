import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalHigherBridge
/-!
# Actual fourth continuous polar master at extremality

The genuine exterior raw formulas are continuous up to the UV
and have the independently proven extremal IR limits. Hence the
existing physical masterThird/masterFourth readouts have all
four actual radial derivatives with no nonextremal hypothesis.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma endpoint_filled_cont {F G:ℝ→ℂ}
    (E:∀x∈Ioc (0:ℝ) 1,F x=G x)
    (L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F 0)))
    (C:ContinuousOn G (Ioc 0 1)):ContinuousOn F (Icc 0 1):=by
  intro x X
  rcases X.1.eq_or_lt with h|h
  · subst x
    have Z:ContinuousWithinAt F (Ici 0) 0:=continuousWithinAt_Ioi_iff_Ici.mp L
    exact Z.mono Icc_subset_Ici_self
  · have N:Ioc (0:ℝ) 1∈𝓝[Icc (0:ℝ) 1] x:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h),self_mem_nhdsWithin] with y Y U
      exact ⟨Y,U.2⟩
    have D:F=ᶠ[𝓝[Icc (0:ℝ) 1]x]G:=by
      filter_upwards [N] with y U using E y U
    exact (C x ⟨h,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq D (E x ⟨h,X.2⟩)

lemma ext_third_raw_cont {K c:ℝ} {s:ℂ} {Y Q Z:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c)
    (YC:ContinuousOn Y (Icc 0 1)) (QC:ContinuousOn Q (Icc 0 1))
    (ZC:ContinuousOn Z (Icc 0 1)):
    ContinuousOn (lightThirdRaw 3 K c s Y Q Z) (Ioc 0 1):=by
  have L:ContinuousOn (loadP 3 K c) (Ioc 0 1):=(ext_load_continuous K0 rt).mono Ioc_subset_Icc_self
  have LD:ContinuousOn (lightLoadD 3 K c) (Ioc 0 1):=fun x X=>
    (ext_VDD K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have P2:ContinuousOn (lightPdd 3) (Ioc 0 1):=fun x _=>(lightPdd_D 3 x).continuousAt.continuousWithinAt
  have B:ContinuousOn (higherB 3 s 1) (Ioc 0 1):=fun x _=>(higherB_D 3 s 1 x).continuousAt.continuousWithinAt
  have P:ContinuousOn extP (Ioc 0 1):=fun x _=>(extPD_actual x).continuousAt.continuousWithinAt
  exact (((LD.mul (YC.mono Ioc_subset_Icc_self)).add
    ((L.sub P2).mul (QC.mono Ioc_subset_Icc_self))).sub
    (B.mul (ZC.mono Ioc_subset_Icc_self))).div P (fun x X=>ext_p_nonzero X)

lemma ext_fourth_raw_cont {K c:ℝ} {s:ℂ} {Y Q Z W:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c)
    (YC:ContinuousOn Y (Icc 0 1)) (QC:ContinuousOn Q (Icc 0 1))
    (ZC:ContinuousOn Z (Icc 0 1)) (WC:ContinuousOn W (Icc 0 1)):
    ContinuousOn (lightFourthRaw 3 K c s Y Q Z W) (Ioc 0 1):=by
  have L:ContinuousOn (loadP 3 K c) (Ioc 0 1):=(ext_load_continuous K0 rt).mono Ioc_subset_Icc_self
  have LD:ContinuousOn (lightLoadD 3 K c) (Ioc 0 1):=fun x X=>
    (ext_VDD K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have LDD:ContinuousOn (lightLoadDD 3 K c) (Ioc 0 1):=fun x X=>
    (ext_VDDD K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have P2:ContinuousOn (lightPdd 3) (Ioc 0 1):=fun x _=>(lightPdd_D 3 x).continuousAt.continuousWithinAt
  have P3:ContinuousOn (lightPddd 3) (Ioc 0 1):=fun x _=>(lightPddd_D 3 x).continuousAt.continuousWithinAt
  have B:ContinuousOn (higherB 3 s 2) (Ioc 0 1):=fun x _=>(higherB_D 3 s 2 x).continuousAt.continuousWithinAt
  have P:ContinuousOn extP (Ioc 0 1):=fun x _=>(extPD_actual x).continuousAt.continuousWithinAt
  have G:ContinuousOn (lightFourthSource 3 K c Y Q Z) (Ioc 0 1):=
    ((LDD.mul (YC.mono Ioc_subset_Icc_self)).add
      (((LD.const_mul 2).sub P3).mul (QC.mono Ioc_subset_Icc_self))).add
        ((L.sub (P2.const_mul 3)).mul (ZC.mono Ioc_subset_Icc_self))
  exact (G.sub (B.mul (WC.mono Ioc_subset_Icc_self))).div P (fun x X=>ext_p_nonzero X)

theorem ext_regular_fourth {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:Polar.Regular 3 K c s Y D):
    RegularFourth 3 K c s Y D (filledAccel 3 K c s Y D)
      (masterThird 3 K c s Y D) (masterFourth 3 K c s Y D):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=lightFilledSecond 3 K c s Y D
  let t:=lightFilledThird 3 K c s y q z
  let v:=lightFilledFourth 3 K c s y q z t
  have RD:=ext_regular_second K0 rt S s0 R
  have C:ContinuousOn (fun x:ℝ=>1-x) (Icc 0 1):=(continuous_const.sub continuous_id).continuousOn
  have YC:ContinuousOn y (Icc 0 1):=R.fieldC.comp C reverse_maps
  have QC:ContinuousOn q (Icc 0 1):=(R.slopeC.comp C reverse_maps).neg
  have ZC:ContinuousOn z (Icc 0 1):=RD.accelC.comp C reverse_maps
  have TC:ContinuousOn t (Icc 0 1):=endpoint_filled_cont
    (fun x X=>if_neg X.1.ne') (ext_light_third_tip K0 rt S s0 R)
    (ext_third_raw_cont K0 rt YC QC ZC)
  have VC:ContinuousOn v (Icc 0 1):=endpoint_filled_cont
    (fun x X=>if_neg X.1.ne') (ext_light_fourth_tip K0 rt S s0 R)
    (ext_fourth_raw_cont K0 rt YC QC ZC TC)
  have A:=arbitrary_regular_single K0 rt S s0 R
  have TD:∀x∈Ioo (0:ℝ) 1,HasDerivAt z (t x) x:=by
    intro x X
    apply ((ext_ZD_actual K0 rt S s0 A X).congr_of_eventuallyEq ?_).congr_deriv
    · exact ext_light_third_eq K0 rt S R X
    · filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
      exact (ext_light_master_eq K0 rt S R U).2.2.symm
  have VD:∀x∈Ioo (0:ℝ) 1,HasDerivAt t (v x) x:=by
    intro x X
    apply ((ext_T_actual K0 rt S s0 A X).congr_of_eventuallyEq ?_).congr_deriv
    · exact ext_light_fourth_eq K0 rt S R X
    · filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
      exact (ext_light_third_eq K0 rt S R U).symm
  refine ⟨RD,(TC.comp C reverse_maps).neg,VC.comp C reverse_maps,?_,?_⟩
  · intro u U
    have H:=(TD (1-u) (reverse_chart_open U)).scomp u (reverseD u)
    have E:filledAccel 3 K c s Y D=ᶠ[𝓝 u] (fun x=>z (lightReverse x)):=by
      filter_upwards [] with x
      unfold z lightFilledSecond lightReverse
      rw [show 1-(1-x)=x by ring]
    exact (H.congr_of_eventuallyEq E).congr_deriv (by unfold masterThird t;simp [y,q,z])
  · intro u U
    apply (((VD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg).congr_deriv
    unfold masterFourth v t
    simp [y,q,z]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
