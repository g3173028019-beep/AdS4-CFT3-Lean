import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUVJet
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalHigherBridge
/-!
# True static polar exterior master derivatives through fourth order

The static physically selected decaying throat field
may have a sublinear leading exponent. The genuine
ordinary derivatives on the open exterior are instead
obtained directly from its true radial momentum equation.
This proof differentiates the same rational master
coefficients and project light-coordinate readout
formulas; no nonzero-frequency Volterra solution or
ordinary horizon derivative is assumed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma static_master_accel_actual {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (filledAccel 3 K c 0 Y D u) u:=by
  obtain ⟨Z,H,E⟩:=static_master_second A U
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply H.congr_deriv
  unfold filledAccel masterAccel
  rw [if_neg U.2.ne]
  apply (eq_div_iff f0).mpr
  linear_combination (norm:=ring) E

lemma static_light_real_jet {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightFieldOf Y) (lightSlopeOf D x) x∧
      HasDerivAt (lightSlopeOf D) (lightFilledSecond 3 K c 0 Y D x) x∧
      extP x*lightFilledSecond 3 K c 0 Y D x+extPD x*lightSlopeOf D x=
        loadP 3 K c x*lightFieldOf Y x:=by
  have U:=reverse_chart_open X
  obtain ⟨Z,ZD,E⟩:=static_master_second A U
  have E0:Z=filledAccel 3 K c 0 Y D (1-x):=ZD.unique (static_master_accel_actual A U)
  rw [E0] at ZD E
  have y:HasDerivAt (lightFieldOf Y) (lightSlopeOf D x) x:=by
    apply ((A.wave.field (1-x) U).scomp x (reverseD x)).congr_deriv
    simp [lightSlopeOf,Complex.real_smul]
  have z:HasDerivAt (lightSlopeOf D) (lightFilledSecond 3 K c 0 Y D x) x:=by
    apply ((ZD.scomp x (reverseD x)).neg).congr_deriv
    simp [lightFilledSecond,Complex.real_smul]
  refine ⟨y,z,?_⟩
  unfold extP extPD lightFilledSecond lightSlopeOf loadP lightFieldOf p
  norm_num
  linear_combination (norm:=ring) E

lemma static_light_third_actual {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P:ℝ→ℂ} (A:StaticOuterRegular K c Y D P) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightFilledSecond 3 K c 0 Y D)
      (lightFilledThird 3 K c 0 (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c 0 Y D) x) x:=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=lightFilledSecond 3 K c 0 Y D
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  obtain ⟨YD,QD,E⟩:=static_light_real_jet A X
  have V:=ext_VD K0 rt ⟨X.1.le,X.2.le⟩
  have PD:=ext_pDD x
  have Z:=(((V.fun_mul YD).fun_sub (PD.fun_mul QD))).fun_div (extPD_actual x) p0
  have eq:z=ᶠ[𝓝 x] fun v=>(loadP 3 K c v*y v-extPD v*q v)/extP v:=by
    filter_upwards [Ioo_mem_nhds X.1 X.2] with v U
    apply (eq_div_iff (ext_p_nonzero ⟨U.1,U.2.le⟩)).mpr
    change lightFilledSecond 3 K c 0 Y D v*extP v=loadP 3 K c v*lightFieldOf Y v-extPD v*lightSlopeOf D v
    linear_combination (norm:=ring) (static_light_real_jet A U).2.2
  apply (Z.congr_of_eventuallyEq eq).congr_deriv
  unfold lightFilledThird
  rw [if_neg X.1.ne']
  unfold lightThirdRaw lightThirdSource
  obtain ⟨v1,_,_,p2,_⟩:=ext_higher_coeffs K c
  rw [←v1,←p2,ext_higherB,show (p 3 x:ℂ)=extP x from rfl]
  dsimp [y,q,z] at *
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma static_light_third_equation {K c:ℝ} {Y D:ℝ→ℂ} {x:ℝ} (X:x∈Ioo 0 1):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=lightFilledSecond 3 K c 0 Y D
    let t:=lightFilledThird 3 K c 0 y q z
    extP x*t x+2*extPD x*z x=extVD K c x*y x+(loadP 3 K c x-extPDD x)*q x:=by
  dsimp only
  unfold lightFilledThird
  rw [if_neg X.1.ne']
  unfold lightThirdRaw lightThirdSource
  obtain ⟨v1,_,_,p2,_⟩:=ext_higher_coeffs K c
  rw [←v1,←p2,ext_higherB,show (p 3 x:ℂ)=extP x from rfl]
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  field_simp [p0] <;>ring

lemma static_light_fourth_actual {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P:ℝ→ℂ} (A:StaticOuterRegular K c Y D P) {x:ℝ} (X:x∈Ioo 0 1):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=lightFilledSecond 3 K c 0 Y D
    let t:=lightFilledThird 3 K c 0 y q z
    HasDerivAt t (lightFilledFourth 3 K c 0 y q z t x) x:=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=lightFilledSecond 3 K c 0 Y D
  let t:=lightFilledThird 3 K c 0 y q z
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  obtain ⟨YD,QD,E⟩:=static_light_real_jet A X
  have ZD:=static_light_third_actual K0 rt A X
  have V:=ext_VD K0 rt ⟨X.1.le,X.2.le⟩
  have V2:=ext_VDD K0 rt ⟨X.1.le,X.2.le⟩
  have PD:=ext_pDD x
  have PD2:=ext_pDDD x
  have Z:=((((V2.fun_mul YD).fun_add ((V.fun_sub PD2).fun_mul QD)).fun_sub
    ((PD.const_mul 2).fun_mul ZD))).fun_div (extPD_actual x) p0
  have eq:t=ᶠ[𝓝 x] fun v=>(extVD K c v*y v+(loadP 3 K c v-extPDD v)*q v-2*extPD v*z v)/extP v:=by
    filter_upwards [Ioo_mem_nhds X.1 X.2] with v U
    apply (eq_div_iff (ext_p_nonzero ⟨U.1,U.2.le⟩)).mpr
    change lightFilledThird 3 K c 0 (lightFieldOf Y) (lightSlopeOf D) (lightFilledSecond 3 K c 0 Y D) v*extP v=extVD K c v*lightFieldOf Y v+(loadP 3 K c v-extPDD v)*lightSlopeOf D v-2*extPD v*lightFilledSecond 3 K c 0 Y D v
    linear_combination (norm:=ring) static_light_third_equation (K:=K) (c:=c) (Y:=Y) (D:=D) U
  apply (Z.congr_of_eventuallyEq eq).congr_deriv
  unfold lightFilledFourth
  rw [if_neg X.1.ne']
  unfold lightFourthRaw lightFourthSource
  obtain ⟨v1,v2,_,p2,p3⟩:=ext_higher_coeffs K c
  rw [←v1,←v2,←p2,←p3,ext_higherB,show (p 3 x:ℂ)=extP x from rfl]
  dsimp [y,q,z,t] at *
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*static_light_third_equation (K:=K) (c:=c) (Y:=Y) (D:=D) X

theorem static_master_exterior_higher {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P:ℝ→ℂ} (A:StaticOuterRegular K c Y D P) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (filledAccel 3 K c 0 Y D u) u∧
    HasDerivAt (filledAccel 3 K c 0 Y D) (masterThird 3 K c 0 Y D u) u∧
    HasDerivAt (masterThird 3 K c 0 Y D) (masterFourth 3 K c 0 Y D u) u:=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=lightFilledSecond 3 K c 0 Y D
  let t:=lightFilledThird 3 K c 0 y q z
  have X:=reverse_chart_open U
  refine ⟨static_master_accel_actual A U,?_,?_⟩
  · have H:=(static_light_third_actual K0 rt A X).scomp u (reverseD u)
    have E:filledAccel 3 K c 0 Y D=ᶠ[𝓝 u] (fun x=>z (lightReverse x)):=by
      filter_upwards [] with x
      unfold z lightFilledSecond lightReverse
      rw [show 1-(1-x)=x by ring]
    exact (H.congr_of_eventuallyEq E).congr_deriv (by unfold masterThird;simp)
  · apply (((static_light_fourth_actual K0 rt A X).scomp u (reverseD u)).neg).congr_deriv
    unfold masterFourth
    simp [y,q,z,t]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
