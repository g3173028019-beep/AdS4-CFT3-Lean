import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonThirdActual
/-!
# Full genuine third derivative on the physical closed light slab

The verified second EF master derivative is pulled to the light
radius. The differentiated scalar equation and the shifted causal
comparison furnish the true third derivative and its continuous
closed-exterior extension at the future horizon. All data are
constructed from the actual regular master fields.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def lightFilledSecond (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (x:ℝ):ℂ:=
  filledAccel a K c s Y D (1-x)

lemma lightFilledSecond_eq_raw {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} {x:ℝ} (X:0<x):
    lightFilledSecond a K c s Y D x=lightAccelOf a K c s Y D x:=by
  unfold lightFilledSecond filledAccel lightAccelOf
  have n:1-x≠1:=by linarith
  rw [if_neg n]

structure LightThirdRegular (a K c:ℝ) (s:ℂ) (Y Q Z W:ℝ→ℂ):Prop where
  yC:ContinuousOn Y (Icc 0 1)
  qC:ContinuousOn Q (Icc 0 1)
  zC:ContinuousOn Z (Icc 0 1)
  wC:ContinuousOn W (Icc 0 1)
  yD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (Q x) x
  qD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x
  zD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Z (W x) x
  baseEquation:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+lightB a s x*Q x=loadP a K c x*Y x
  thirdEquation:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*W x+higherB a s 1 x*Z x=lightThirdSource a K c Y Q x

def lightFilledThird (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then lightThirdValue a K c s Y Q Z else lightThirdRaw a K c s Y Q Z x

lemma lightThirdRaw_cont {a K c:ℝ} {s:ℂ} {Y Q Z:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (YC:ContinuousOn Y (Icc 0 1)) (QC:ContinuousOn Q (Icc 0 1))
    (ZC:ContinuousOn Z (Icc 0 1)):
    ContinuousOn (lightThirdRaw a K c s Y Q Z) (Ioc 0 1):=by
  have L:ContinuousOn (loadP a K c) (Ioc 0 1):=
    (load_continuous ha hot K0 rt).mono Ioc_subset_Icc_self
  have LD:ContinuousOn (lightLoadD a K c) (Ioc 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have DD:Continuous (lightPdd a):=continuous_iff_continuousAt.mpr
    (fun x=>(lightPdd_D a x).continuousAt)
  have C:ContinuousOn (lightThirdSource a K c Y Q) (Ioc 0 1):=
    (LD.mul (YC.mono Ioc_subset_Icc_self)).add ((L.sub DD.continuousOn).mul (QC.mono Ioc_subset_Icc_self))
  have B:Continuous (higherB a s 1):=by unfold higherB lightB fp;fun_prop
  have P:Continuous (fun x=>(p a x:ℂ)):=continuous_iff_continuousAt.mpr
    (fun x=>(pD a x).ofReal_comp.continuousAt)
  exact (C.sub (B.continuousOn.mul (ZC.mono Ioc_subset_Icc_self))).div
    P.continuousOn (fun x X=>p_nonzero ha hot X)

/-- Full closed-slab true third derivative from the actual
nonextremal regular polar master. -/
theorem physical_light_third_regular {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (C:0≤s.re)
    (R:Regular a K c s Y D):
    LightThirdRegular a K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond a K c s Y D)
      (lightFilledThird a K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond a K c s Y D)):=by
  let Yl:=lightFieldOf Y
  let Ql:=lightSlopeOf D
  let Zl:=lightFilledSecond a K c s Y D
  let Wl:=lightFilledThird a K c s Yl Ql Zl
  have R2:=regular_second ha hot K0 rt C R
  have YC:=lightFieldC R
  have QC:=lightSlopeC R
  have ZC:ContinuousOn Zl (Icc 0 1):=
    R2.accelC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps
  have YD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Yl (Ql x) x:=fun x X=>lightFieldD R X
  have QD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Ql (Zl x) x:=by
    intro x X
    unfold Zl
    rw [lightFilledSecond_eq_raw X.1]
    exact lightSlopeD ha hot R X
  have E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Zl x+lightB a s x*Ql x=loadP a K c x*Yl x:=by
    intro x X
    unfold Zl
    rw [lightFilledSecond_eq_raw X.1]
    exact lightMasterEquation ha hot R X
  have WrawD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Zl (lightThirdRaw a K c s Yl Ql Zl x) x:=by
    intro x X
    apply lightThirdRaw_D ha hot K0 rt X (YD x X) (QD x X) ?_ (E x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with y Y
    apply (eq_div_iff (p_nonzero ha hot ⟨Y.1,Y.2.le⟩)).2
    linear_combination (norm:=ring) E y Y
  have H:=lightThirdLimit ha hot K0 rt C (YC.mono Ico_subset_Icc_self)
      (QC.mono Ico_subset_Icc_self) (ZC.mono Ico_subset_Icc_self) YD QD E
  have WC:ContinuousOn Wl (Icc 0 1):=by
    have S:=lightThirdRaw_cont (s:=s) ha hot K0 rt YC QC ZC
    intro x X
    rcases X.1.eq_or_lt with e|e
    · subst x
      have T:ContinuousWithinAt Wl (Ici 0) 0:=by
        apply continuousWithinAt_Ioi_iff_Ici.mp
        change Tendsto Wl (𝓝[>](0:ℝ)) (𝓝 (Wl 0))
        have h:Wl 0=lightThirdValue a K c s Yl Ql Zl:=by simp [Wl,lightFilledThird]
        rw [h]
        apply H.2.congr'
        filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
        exact (if_neg X.ne').symm
      exact T.mono Icc_subset_Ici_self
    · have N:Ioc (0:ℝ) 1∈𝓝[Icc (0:ℝ) 1] x:=by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds e),self_mem_nhdsWithin] with y Y T
        exact ⟨Y,T.2⟩
      have D:Wl=ᶠ[𝓝[Icc (0:ℝ) 1] x]lightThirdRaw a K c s Yl Ql Zl:=by
        filter_upwards [N] with y Y
        exact if_neg Y.1.ne'
      exact (S x ⟨e,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq D (if_neg e.ne')
  refine ⟨YC,QC,ZC,WC,YD,QD,?_,E,?_⟩
  · intro x X
    change HasDerivAt Zl (Wl x) x
    unfold Wl lightFilledThird
    rw [if_neg X.1.ne']
    exact WrawD x X
  · intro x X
    change (p a x:ℂ)*Wl x+higherB a s 1 x*Zl x=lightThirdSource a K c Yl Ql x
    unfold Wl lightFilledThird
    rw [if_neg X.1.ne']
    unfold lightThirdRaw
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
