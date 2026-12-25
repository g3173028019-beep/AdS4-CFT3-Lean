import AdS4CFT3.HydroElectricRNFiniteKHotAxialHigherCore
/-!
# True third hot axial derivative and physical radial C² master jet

Differentiate the actual light-coordinate polynomial master
ODE. The new first-order equation for the highest jet has
coefficient 2p'+2s and a smooth forcing built from the two
previous continuous true derivatives. The shifted causal
comparison fixes the actual limiting third derivative even
at static and real-frequency axes. Reverse the light chart
to the physical radial coordinate.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat

def axialThirdSource (a K c:ℝ) (Y Q:ℝ→ℂ) (x:ℝ):ℂ:=
  loadAD a c x*Y x+(loadA a K c x-lightPdd a x)*Q x
def axialThirdRaw (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ) (x:ℝ):ℂ:=
  (axialThirdSource a K c Y Q x-higherB a s 1 x*Z x)/(p a x:ℂ)
def axialThirdTip (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ):ℂ:=
  (loadADD a*Y 0+(2*loadAD a c 0-lightPddd a 0)*Q 0+
    (loadA a K c 0-3*lightPdd a 0)*Z 0)/(3*(tipK a:ℂ)+2*s)
def axialThird (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then axialThirdTip a K c s Y Q Z else axialThirdRaw a K c s Y Q Z x

lemma axial_third_raw_derivative {a K c:ℝ} {s:ℂ} {Y Q Z:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    {x:ℝ} (X:x∈Ioo 0 1) (YD:HasDerivAt Y (Q x) x) (QD:HasDerivAt Q (Z x) x)
    (E:Z=ᶠ[𝓝 x] axialLightAccel a K c s Y Q)
    (R:(p a x:ℂ)*Z x+lightB a s x*Q x=loadA a K c x*Y x):
    HasDerivAt Z (axialThirdRaw a K c s Y Q Z x) x:=by
  have n:=p_nonzero ha hot ⟨X.1,X.2.le⟩
  have P:HasDerivAt (fun x=>(p a x:ℂ)) (-(fp a (1-x):ℂ)) x:=(pD a x).ofReal_comp
  have L:=loadA_D a K c x
  have B:=lightB_deriv a s x
  apply ((((L.mul YD).sub (B.mul QD)).fun_div P n).congr_of_eventuallyEq E).congr_deriv
  unfold axialThirdRaw axialThirdSource higherB lightB at *
  simp only [Pi.sub_apply,Pi.mul_apply,ofReal_neg]
  push_cast
  field_simp [n]
  linear_combination (norm:=ring) -(fp a (1-x):ℂ)*R

/-- Same true global master, now through three ordinary derivatives. -/
theorem actual_axial_light_third {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (S:0≤s.re) (R:RegularEF a K c s Y D):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=axialLightSecond a K c s y q
    let w:=axialThird a K c s y q z
    ContinuousOn z (Icc 0 1)∧ContinuousOn w (Icc 0 1)∧
    (∀x∈Ioo (0:ℝ) 1,HasDerivAt q (z x) x)∧(∀x∈Ioo (0:ℝ) 1,HasDerivAt z (w x) x):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=axialLightSecond a K c s y q
  let w:=axialThirdRaw a K c s y q z
  let g:=axialThirdSource a K c y q
  have YC:=axial_light_fieldC R
  have QC:=axial_light_slopeC R
  obtain ⟨ZC,QD,E⟩:=actual_axial_light_second ha hot S R
  have YD:∀x∈Ioo (0:ℝ) 1,HasDerivAt y (q x) x:=fun x X=>axial_light_fieldD R X
  have Pdd:ContinuousOn (lightPdd a) (Icc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have GC:ContinuousOn g (Icc 0 1):=((loadAD_C a c).continuousOn.mul YC).add
    (((loadA_C a K c).continuousOn.sub Pdd).mul QC)
  have Y0:=boundary_derivative (YC.mono Ico_subset_Icc_self) (QC.mono Ico_subset_Icc_self) YD
  have Q0:=boundary_derivative (QC.mono Ico_subset_Icc_self) (ZC.mono Ico_subset_Icc_self) QD
  have G0:HasDerivWithinAt g (loadADD a*y 0+(2*loadAD a c 0-lightPddd a 0)*q 0+
      (loadA a K c 0-lightPdd a 0)*z 0) (Ici 0) 0:=by
    apply (((loadAD_D a c 0).hasDerivWithinAt.mul Y0).add
      (((loadA_D a K c 0).sub (lightPdd_D a 0)).hasDerivWithinAt.mul Q0)).congr_deriv
    simp only [Pi.sub_apply]
    dsimp only [y,q,z]
    ring
  have Wd:∀x∈Ioo (0:ℝ) 1,HasDerivAt z (w x) x:=by
    intro x X
    apply axial_third_raw_derivative ha hot X (YD x X) (QD x X) ?_ (E x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    exact if_neg V.1.ne'
  have WE:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*w x+higherB a s 1 x*z x=g x:=by
    intro x X
    unfold w axialThirdRaw g
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring
  obtain ⟨_,_,L⟩:=higher_horizon_comparison 1 ha hot S (ZC.mono Ico_subset_Icc_self)
    (GC.mono Ico_subset_Icc_self) Wd WE G0
  have T:Tendsto w (𝓝[>](0:ℝ)) (𝓝 (axialThirdTip a K c s y q z)):=by
    convert L using 2
    unfold axialThirdTip lightPdd
    norm_num <;>ring
  have WC:ContinuousOn w (Ioc 0 1):=by
    have B:ContinuousOn (higherB a s 1) (Ioc 0 1):=by unfold higherB lightB fp;fun_prop
    exact ((GC.mono Ioc_subset_Icc_self).sub (B.mul (ZC.mono Ioc_subset_Icc_self))).div
      (fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt) (fun x X=>p_nonzero ha hot X)
  refine ⟨ZC,light_fill_continuous WC T,QD,?_⟩
  intro x X
  unfold axialThird
  rw [if_neg X.1.ne']
  exact Wd x X

def axialHotSecond (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  axialLightSecond a K c s (lightFieldOf Y) (lightSlopeOf D) (1-u)
def axialHotThird (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  -axialThird a K c s (lightFieldOf Y) (lightSlopeOf D)
    (axialLightSecond a K c s (lightFieldOf Y) (lightSlopeOf D)) (1-u)

structure HotAxialThirdRegular (a K c:ℝ) (s:ℂ) (Y D Z W:ℝ→ℂ):Prop where
  base:RegularEF a K c s Y D
  secondC:ContinuousOn Z (Icc 0 1)
  thirdC:ContinuousOn W (Icc 0 1)
  secondD:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u
  thirdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Z (W u) u

theorem actual_axial_hot_third_regular {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (S:0≤s.re) (R:RegularEF a K c s Y D):HotAxialThirdRegular a K c s Y D
      (axialHotSecond a K c s Y D) (axialHotThird a K c s Y D):=by
  obtain ⟨ZC,WC,QD,WD⟩:=actual_axial_light_third ha hot S R
  have rd:ContinuousOn (fun x:ℝ=>1-x) (Icc 0 1):=(continuous_const.sub continuous_id).continuousOn
  refine ⟨R,ZC.comp rd reverse_maps,(WC.comp rd reverse_maps).neg,?_,?_⟩
  · intro u U
    have V:=((QD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg
    apply (V.congr_of_eventuallyEq ?_).congr_deriv
    · simp [axialHotSecond,Complex.real_smul]
    · filter_upwards [] with v
      simp [lightSlopeOf]
  · intro u U
    apply ((WD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).congr_deriv
    simp [axialHotThird,Complex.real_smul]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
