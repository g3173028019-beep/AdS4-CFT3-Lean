import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipFourthValue
/-!
# True original polar RegularFourth on analytically continued branch
The actual global polar higher jets defined from the
analytic tip extension coincide with the earlier
canonical filledAccel/masterThird/masterFourth definitions.
Thus the existing physical original polar fourth-jet
interface is attained on the genuine damped branch,
without a causal comparison premise.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

theorem actual_polar_fourth_from_analytic_tip {a K c r:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S:s∈frobDisk a)
    {Y D g:ℝ→ℂ} (B:Regular a K c s Y D)
    (r0:0<r) (r1:r<1) (A:AnalyticAt ℝ g 1) (H:EqOn Y g (Icc (1-r) 1)):
    RegularFourth a K c s Y D (filledAccel a K c s Y D)
      (masterThird a K c s Y D) (masterFourth a K c s Y D):=by
  let h:=fun x:ℝ=>g (1-x)
  obtain ⟨ρ,ρ0,ρr,YL,QL,J⟩:=actual_polar_local_analytic_jets B A r0 r1 H
  have ρ1:ρ<1:=ρr.trans r1
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=continuedPolarSecond a K c s Y D h
  let w:=continuedPolarThird a K c s y q z h
  let t:=continuedPolarFourth a K c s y q z w h
  obtain ⟨R,ZL,WL,TL⟩:=actual_continued_polar_fourth ha hot K0 rt B ρ0 ρ1 QL J
  have Z0:z 0=lightSecondValue a K c s Y D:=continued_light_second_value ha hot K0 rt S R.third
  have W0:w 0=lightThirdValue a K c s y q z:=continued_light_third_value ha hot K0 rt S R
  have T0:t 0=lightFourthValue a K c s y q z w:=
    continued_light_fourth_value ha hot K0 rt S ρ0 R TL (J 0 ⟨le_rfl,ρ0.le⟩ 4).2
  have ZE:z=lightFilledSecond a K c s Y D:=by
    funext x
    by_cases X:x=0
    · subst x
      rw [Z0]
      simp [lightFilledSecond,filledAccel]
    · unfold z continuedPolarSecond lightFilledSecond filledAccel lightAccelOf
      have X':1-x≠1:=by intro E;apply X;linarith
      rw [if_neg X,if_neg X']
  have WE:w=lightFilledThird a K c s y q z:=by
    funext x
    by_cases X:x=0
    · subst x
      rw [W0]
      simp [lightFilledThird]
    · unfold w continuedPolarThird lightFilledThird
      rw [if_neg X,if_neg X]
  have TE:t=lightFilledFourth a K c s y q z w:=by
    funext x
    by_cases X:x=0
    · subst x
      rw [T0]
      simp [lightFilledFourth]
    · unfold t continuedPolarFourth lightFilledFourth
      rw [if_neg X,if_neg X]
  have R4:LightFourthRegular a K c s y q (lightFilledSecond a K c s Y D)
      (lightFilledThird a K c s y q (lightFilledSecond a K c s Y D))
      (lightFilledFourth a K c s y q (lightFilledSecond a K c s Y D)
        (lightFilledThird a K c s y q (lightFilledSecond a K c s Y D))):=by
    rw [←ZE,←WE,←TE]
    exact R
  have R3:=R4.third
  have rd:ContinuousOn (fun x:ℝ=>1-x) (Icc 0 1):=(continuous_const.sub continuous_id).continuousOn
  have C:ContinuousOn (filledAccel a K c s Y D) (Icc 0 1):=by
    have T:=R3.zC.comp rd reverse_maps
    apply T.congr
    intro u U
    simp only [Function.comp_def,lightFilledSecond]
    rw [show 1-(1-u)=u by ring]
  have Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (filledAccel a K c s Y D u) u:=by
    intro u U
    have T:=((R3.qD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg
    apply (T.congr_of_eventuallyEq ?_).congr_deriv
    · simp [lightFilledSecond,Complex.real_smul]
    · filter_upwards [] with x
      simp [q,lightSlopeOf]
  refine ⟨⟨B,C,Q⟩,(R3.wC.comp rd reverse_maps).neg,R4.tC.comp rd reverse_maps,?_,?_⟩
  · intro u U
    have T:=(R3.zD (1-u) (reverse_chart_open U)).scomp u (reverseD u)
    have E:filledAccel a K c s Y D=ᶠ[𝓝 u] (fun x=>lightFilledSecond a K c s Y D (lightReverse x)):=by
      filter_upwards [] with x
      unfold lightFilledSecond lightReverse
      rw [show 1-(1-x)=x by ring]
    apply (T.congr_of_eventuallyEq E).congr_deriv
    unfold masterThird
    simp [y,q]
  · intro u U
    apply (((R4.wD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg).congr_deriv
    unfold masterFourth
    simp [y,q]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
