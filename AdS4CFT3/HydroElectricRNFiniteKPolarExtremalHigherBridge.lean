import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalHigherLimits
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularSecond
import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonFourthPhysical
/-!
# True extremal higher derivative and project master jet dictionary

The actual compact higher derivatives are compared with the
existing masterThird/masterFourth readout formulas. The comparison
is both on the open exterior and at the genuine horizon limits.
No new choice of physical representative is made.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma ext_higher_coeffs (K c:ℝ) :
    extVD K c=lightLoadD 3 K c ∧ extVDD K c=lightLoadDD 3 K c ∧
      extVDDD K c=lightLoadDDD 3 K c ∧ extPDD=lightPdd 3 ∧ extPDDD=lightPddd 3:=by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · funext x;unfold extPDD lightPdd fppRN;push_cast;ring
  · funext x;unfold extPDDD lightPddd;push_cast;norm_num

lemma ext_higherB (s:ℂ) (n:ℕ) (x:ℝ):
    higherB 3 s n x=((n:ℂ)+1)*extPD x+2*s:=by
  unfold higherB lightB extPD
  ring

lemma ext_light_master_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    regularLight Y x=lightFieldOf Y x ∧
      extLightSlope K c s (regularLight Y) x=lightSlopeOf D x ∧
      extZ K c s (regularLight Y) x=lightFilledSecond 3 K c s Y D x:=by
  refine ⟨?_,ext_regularLight_slope_eq K0 rt S A X,?_⟩
  · unfold regularLight lightFieldOf;exact compactExtend_eq _ ⟨X.1.le,X.2.le⟩
  · have U:1-x∈Ioo (0:ℝ) 1:=reverse_chart_open X
    have E:=ext_regularLight_Z_eq K0 rt S A U
    rw [show 1-(1-x)=x by ring] at E
    unfold lightFilledSecond
    rw [filledAccel,if_neg U.2.ne]
    exact E

lemma ext_light_third_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    extZD K c s (regularLight Y) x=
      lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D) x:=by
  obtain ⟨E,Q,Z⟩:=ext_light_master_eq K0 rt S A X
  obtain ⟨v1,_,_,p2,_⟩:=ext_higher_coeffs K c
  unfold extZD extZF lightFilledThird lightThirdRaw lightThirdSource
  rw [if_neg X.1.ne',E,Q,Z,v1,p2,ext_higherB]
  congr 1 <;> norm_num <;> ring

lemma ext_light_fourth_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:Polar.Regular 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    extTD K c s (regularLight Y) x=
      lightFilledFourth 3 K c s (lightFieldOf Y) (lightSlopeOf D)
        (lightFilledSecond 3 K c s Y D)
        (lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D)
          (lightFilledSecond 3 K c s Y D)) x:=by
  obtain ⟨E,Q,Z⟩:=ext_light_master_eq K0 rt S A X
  obtain ⟨v1,v2,_,p2,p3⟩:=ext_higher_coeffs K c
  have T:=ext_light_third_eq K0 rt S A X
  unfold extTD extTF lightFilledFourth lightFourthRaw lightFourthSource
  rw [if_neg X.1.ne',E,Q,Z,T,v1,v2,p2,p3,ext_higherB]
  congr 1 <;> norm_num <;> ring

lemma ext_third_value_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    extThirdValue K c s (Y 1)=lightThirdValue 3 K c s
      (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D):=by
  obtain ⟨v1,v2,_,p2,p3⟩:=ext_higher_coeffs K c
  have Q:lightSlopeOf D 0=loadP 3 K c 0*Y 1/(2*s):=by
    unfold lightSlopeOf;norm_num
    rw [(arbitrary_extremal_indicial K0 rt S s0 A).1];ring
  have Z:lightFilledSecond 3 K c s Y D 0=extSecondValue K c s (Y 1):=by
    simp [lightFilledSecond,filledAccel,ext_secondValue_eq K0 rt S s0 A]
  unfold extThirdValue lightThirdValue
  rw [Q,Z,v1,v2,p2,p3]
  norm_num [lightFieldOf,tipK]

lemma ext_fourth_value_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    extFourthValue K c s (Y 1)=lightFourthValue 3 K c s
      (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D)
      (lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D)):=by
  obtain ⟨v1,v2,v3,p2,p3⟩:=ext_higher_coeffs K c
  have Q:lightSlopeOf D 0=loadP 3 K c 0*Y 1/(2*s):=by
    unfold lightSlopeOf;norm_num
    rw [(arbitrary_extremal_indicial K0 rt S s0 A).1];ring
  have Z:lightFilledSecond 3 K c s Y D 0=extSecondValue K c s (Y 1):=by
    simp [lightFilledSecond,filledAccel,ext_secondValue_eq K0 rt S s0 A]
  have T:lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D) 0=
      extThirdValue K c s (Y 1):=by
    simp [lightFilledThird,ext_third_value_eq K0 rt S s0 A]
  unfold extFourthValue lightFourthValue
  rw [Q,Z,T,v1,v2,v3,p2,p3]
  norm_num [lightFieldOf,tipK,extPDDDD]

lemma ext_light_third_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    let T:=lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D)
    Tendsto T (𝓝[>](0:ℝ)) (𝓝 (T 0)):=by
  have R:=arbitrary_regular_single K0 rt S s0 A
  have W:=ext_third_limit K0 rt S s0 R
  rw [ext_third_value_eq K0 rt S s0 A] at W
  dsimp only
  rw [show lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D) 0=
    lightThirdValue 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D) by simp [lightFilledThird]]
  apply W.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact ext_light_third_eq K0 rt S A X

lemma ext_light_fourth_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (A:Polar.Regular 3 K c s Y D):
    let T:=lightFilledFourth 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D)
      (lightFilledThird 3 K c s (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c s Y D))
    Tendsto T (𝓝[>](0:ℝ)) (𝓝 (T 0)):=by
  have R:=arbitrary_regular_single K0 rt S s0 A
  have W:=ext_fourth_limit K0 rt S s0 R
  rw [ext_fourth_value_eq K0 rt S s0 A] at W
  change Tendsto _ _ (𝓝 (lightFilledFourth _ _ _ _ _ _ _ _ 0))
  rw [lightFilledFourth,if_pos rfl]
  apply W.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact ext_light_fourth_eq K0 rt S A X

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
