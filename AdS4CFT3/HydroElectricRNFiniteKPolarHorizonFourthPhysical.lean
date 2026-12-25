import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonFourthActual
import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonThirdPhysical
/-!
# Actual fourth continuous EF derivative of the physical polar master

The two differentiated physical light equations have genuine
ordinary derivatives, and their upper horizon derivative extensions
follow from the causal weighted comparison. This gives enough
regularity for the metric representative's second derivatives,
including the component that contains the second invariant derivative.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

structure LightFourthRegular (a K c:ℝ) (s:ℂ) (Y Q Z W T:ℝ→ℂ):Prop where
  third:LightThirdRegular a K c s Y Q Z W
  tC:ContinuousOn T (Icc 0 1)
  wD:∀x∈Ioo (0:ℝ) 1,HasDerivAt W (T x) x
  fourthEquation:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*T x+higherB a s 2 x*W x=
    lightFourthSource a K c Y Q Z x

def lightFilledFourth (a K c:ℝ) (s:ℂ) (Y Q Z W:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then lightFourthValue a K c s Y Q Z W else lightFourthRaw a K c s Y Q Z W x

lemma lightFourthRaw_cont {a K c:ℝ} {s:ℂ} {Y Q Z W:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (YC:ContinuousOn Y (Icc 0 1)) (QC:ContinuousOn Q (Icc 0 1))
    (ZC:ContinuousOn Z (Icc 0 1)) (WC:ContinuousOn W (Icc 0 1)):
    ContinuousOn (lightFourthRaw a K c s Y Q Z W) (Ioc 0 1):=by
  have L:ContinuousOn (loadP a K c) (Ioc 0 1):=
    (load_continuous ha hot K0 rt).mono Ioc_subset_Icc_self
  have LD:ContinuousOn (lightLoadD a K c) (Ioc 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have LDD:ContinuousOn (lightLoadDD a K c) (Ioc 0 1):=
    fun x X=>(light_load_DDD ha hot K0 rt ⟨X.1.le,X.2⟩).continuousAt.continuousWithinAt
  have Pd:ContinuousOn (lightPdd a) (Ioc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have Pdd:ContinuousOn (lightPddd a) (Ioc 0 1):=fun x _=>(lightPddd_D a x).continuousAt.continuousWithinAt
  have G:ContinuousOn (lightFourthSource a K c Y Q Z) (Ioc 0 1):=
    ((LDD.mul (YC.mono Ioc_subset_Icc_self)).add
      (((LD.const_mul 2).sub Pdd).mul (QC.mono Ioc_subset_Icc_self))).add
        ((L.sub (Pd.const_mul 3)).mul (ZC.mono Ioc_subset_Icc_self))
  have B:ContinuousOn (higherB a s 2) (Ioc 0 1):=
    fun x _=>(higherB_D a s 2 x).continuousAt.continuousWithinAt
  have P:ContinuousOn (fun x=>(p a x:ℂ)) (Ioc 0 1):=
    fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt
  exact (G.sub (B.mul (WC.mono Ioc_subset_Icc_self))).div P
    (fun x X=>p_nonzero ha hot X)

theorem light_fourth_regular {a K c:ℝ} {s:ℂ} {Y Q Z W:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (C:0≤s.re)
    (R:LightThirdRegular a K c s Y Q Z W):
    LightFourthRegular a K c s Y Q Z W (lightFilledFourth a K c s Y Q Z W):=by
  let T:=lightFilledFourth a K c s Y Q Z W
  have TD:∀x∈Ioo (0:ℝ) 1,HasDerivAt W (lightFourthRaw a K c s Y Q Z W x) x:=by
    intro x X
    apply lightFourthRaw_D ha hot K0 rt X (R.yD x X) (R.qD x X) (R.zD x X) ?_ (R.thirdEquation x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with y U
    unfold lightThirdRaw
    apply (eq_div_iff (p_nonzero ha hot ⟨U.1,U.2.le⟩)).2
    linear_combination (norm:=ring) R.thirdEquation y U
  have H:=lightFourthLimit ha hot K0 rt C (R.yC.mono Ico_subset_Icc_self)
    (R.qC.mono Ico_subset_Icc_self) (R.zC.mono Ico_subset_Icc_self)
    (R.wC.mono Ico_subset_Icc_self) R.yD R.qD R.zD R.thirdEquation
  refine ⟨R,?_,?_,?_⟩
  · have F:=lightFourthRaw_cont (s:=s) ha hot K0 rt R.yC R.qC R.zC R.wC
    intro x X
    rcases X.1.eq_or_lt with e|e
    · subst x
      have U:ContinuousWithinAt T (Ici 0) 0:=by
        apply continuousWithinAt_Ioi_iff_Ici.mp
        change Tendsto T (𝓝[>](0:ℝ)) (𝓝 (T 0))
        have h:T 0=lightFourthValue a K c s Y Q Z W:=by simp [T,lightFilledFourth]
        rw [h]
        apply H.2.congr'
        filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
        exact (if_neg X.ne').symm
      exact U.mono Icc_subset_Ici_self
    · have N:Ioc (0:ℝ) 1∈𝓝[Icc (0:ℝ) 1] x:=by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds e),self_mem_nhdsWithin] with y Y U
        exact ⟨Y,U.2⟩
      have D:T=ᶠ[𝓝[Icc (0:ℝ) 1] x]lightFourthRaw a K c s Y Q Z W:=by
        filter_upwards [N] with y U
        exact if_neg U.1.ne'
      exact (F x ⟨e,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq D (if_neg e.ne')
  · intro x X
    change HasDerivAt W (T x) x
    unfold T lightFilledFourth
    rw [if_neg X.1.ne']
    exact TD x X
  · intro x X
    change (p a x:ℂ)*T x+higherB a s 2 x*W x=lightFourthSource a K c Y Q Z x
    unfold T lightFilledFourth
    rw [if_neg X.1.ne']
    unfold lightFourthRaw
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring

def masterThird (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  -lightFilledThird a K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond a K c s Y D) (1-u)

def masterFourth (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  lightFilledFourth a K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond a K c s Y D)
    (lightFilledThird a K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond a K c s Y D)) (1-u)

structure RegularFourth (a K c:ℝ) (s:ℂ) (Y D Z W T:ℝ→ℂ):Prop where
  second:RegularSecond a K c s Y D Z
  thirdC:ContinuousOn W (Icc 0 1)
  fourthC:ContinuousOn T (Icc 0 1)
  thirdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Z (W u) u
  fourthD:∀u∈Ioo (0:ℝ) 1,HasDerivAt W (T u) u

/-- True third and fourth derivatives returned to the actual
EF inverse-radius chart, with the correct odd-derivative sign. -/
theorem regular_fourth {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (C:0≤s.re)
    (R:Regular a K c s Y D):
    RegularFourth a K c s Y D (filledAccel a K c s Y D)
      (masterThird a K c s Y D) (masterFourth a K c s Y D):=by
  have R3:=physical_light_third_regular ha hot K0 rt C R
  have R4:=light_fourth_regular ha hot K0 rt C R3
  refine ⟨regular_second ha hot K0 rt C R,
    (R3.wC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg,
    R4.tC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps,?_,?_⟩
  · intro u U
    have H:= (R3.zD (1-u) (reverse_chart_open U)).scomp u (reverseD u)
    have E:filledAccel a K c s Y D=ᶠ[𝓝 u] (fun x=>lightFilledSecond a K c s Y D (lightReverse x)):=by
      filter_upwards [] with x
      unfold lightFilledSecond lightReverse
      rw [show 1-(1-x)=x by ring]
    apply (H.congr_of_eventuallyEq E).congr_deriv
    unfold masterThird
    simp
  · intro u U
    apply (((R4.wD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg).congr_deriv
    unfold masterFourth
    simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
