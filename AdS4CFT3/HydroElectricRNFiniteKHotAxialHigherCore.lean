import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonThirdActual
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalC2
/-!
# Nonextremal genuine axial master derivatives at the future horizon

The axial polynomial potential is not the polar rational
potential. Use the already proved generic causal weighted
first-order horizon comparison directly with this polynomial
load. The actual derivative of a continuous strong master
satisfies the same regular-singular light equation; the
comparison proves its true second and third derivatives
extend through the simple zero of f, including s=0.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat

def loadA (a K c x:ℝ):ℂ:=V a K c (1-x)
def loadAD (a c x:ℝ):ℂ:=((c-8*a*(1-x):ℝ):ℂ)
def loadADD (a:ℝ):ℂ:=8*(a:ℂ)
lemma loadA_D (a K c x:ℝ):HasDerivAt (loadA a K c) (loadAD a c x) x:=by
  let P:=fun u:ℝ=>1-u
  have D:HasDerivAt P (-1) x:=reverseD x
  have H:=((hasDerivAt_const x K).sub (D.const_mul c)).add ((D.fun_pow 2).const_mul (4*a))
  apply H.ofReal_comp.congr_deriv
  unfold loadAD P
  norm_num <;>push_cast <;>ring
lemma loadAD_D (a c x:ℝ):HasDerivAt (loadAD a c) (loadADD a) x:=by
  have D:=((hasDerivAt_const x c).sub ((reverseD x).const_mul (8*a))).ofReal_comp
  apply D.congr_deriv
  unfold loadADD
  push_cast
  ring
lemma loadA_C (a K c:ℝ):Continuous (loadA a K c):=continuous_iff_continuousAt.mpr (fun x=>(loadA_D a K c x).continuousAt)
lemma loadAD_C (a c:ℝ):Continuous (loadAD a c):=continuous_iff_continuousAt.mpr (fun x=>(loadAD_D a c x).continuousAt)

def axialLightAccel (a K c:ℝ) (s:ℂ) (Y Q:ℝ→ℂ) (x:ℝ):ℂ:=
  (loadA a K c x*Y x-lightB a s x*Q x)/(p a x:ℂ)
def axialLightSecondTip (a K c:ℝ) (s:ℂ) (Y Q:ℝ→ℂ):ℂ:=
  (loadAD a c 0*Y 0+(loadA a K c 0-(fppRN a 1:ℂ))*Q 0)/(2*(tipK a:ℂ)+2*s)
def axialLightSecond (a K c:ℝ) (s:ℂ) (Y Q:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then axialLightSecondTip a K c s Y Q else axialLightAccel a K c s Y Q x

lemma axial_light_fieldC {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:RegularEF a K c s Y D):
    ContinuousOn (lightFieldOf Y) (Icc 0 1):=
  R.fieldC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps
lemma axial_light_slopeC {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:RegularEF a K c s Y D):
    ContinuousOn (lightSlopeOf D) (Icc 0 1):=
  (R.slopeC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg
lemma axial_light_fieldD {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:RegularEF a K c s Y D)
    {x:ℝ} (X:x∈Ioo 0 1):HasDerivAt (lightFieldOf Y) (lightSlopeOf D x) x:=by
  obtain ⟨Z,y,_,_⟩:=R.equation (1-x) (reverse_chart_open X)
  apply (y.scomp x (reverseD x)).congr_deriv
  simp [lightSlopeOf,Complex.real_smul]
lemma axial_light_slopeD {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (R:RegularEF a K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightSlopeOf D) (axialLightAccel a K c s (lightFieldOf Y) (lightSlopeOf D) x) x:=by
  obtain ⟨Z,_,d,E⟩:=R.equation (1-x) (reverse_chart_open X)
  apply ((d.scomp x (reverseD x)).neg).congr_deriv
  simp only [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,neg_neg]
  unfold axialLightAccel loadA lightB p lightFieldOf lightSlopeOf
  apply (eq_div_iff (p_nonzero ha hot ⟨X.1,X.2.le⟩)).mpr
  unfold p at *
  linear_combination (norm:=ring) E
lemma axial_light_accel_eq {a K c:ℝ} {s:ℂ} {Y Q:ℝ→ℂ} (ha:0≤a) (hot:a<3) {x:ℝ} (X:x∈Ioo 0 1):
    (p a x:ℂ)*axialLightAccel a K c s Y Q x+lightB a s x*Q x=loadA a K c x*Y x:=by
  unfold axialLightAccel
  field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring

/-- Fill a genuine right limit, preserving exactly the open values. -/
lemma light_fill_continuous {P:ℝ→ℂ} {z:ℂ} (C:ContinuousOn P (Ioc 0 1))
    (T:Tendsto P (𝓝[>](0:ℝ)) (𝓝 z)):
    ContinuousOn (fun x:ℝ=>if x=0 then z else P x) (Icc 0 1):=by
  let F:=fun x:ℝ=>if x=0 then z else P x
  intro x X
  rcases X.1.eq_or_lt with e|e
  · subst x
    have T':ContinuousWithinAt F (Ici 0) 0:=by
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F 0))
      rw [show F 0=z by simp [F]]
      apply T.congr'
      filter_upwards [self_mem_nhdsWithin] with y (Y:0<y)
      exact (if_neg Y.ne').symm
    exact T'.mono Icc_subset_Ici_self
  · have N:Ioc (0:ℝ) 1∈𝓝[Icc (0:ℝ) 1] x:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds e),self_mem_nhdsWithin] with y Y E
      exact ⟨Y,E.2⟩
    have D:F=ᶠ[𝓝[Icc (0:ℝ) 1] x]P:=by
      filter_upwards [N] with y Y
      exact if_neg Y.1.ne'
    exact (C x ⟨e,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq D (if_neg e.ne')

theorem actual_axial_light_second {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (S:0≤s.re) (R:RegularEF a K c s Y D):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=axialLightSecond a K c s y q
    ContinuousOn z (Icc 0 1)∧(∀x∈Ioo (0:ℝ) 1,HasDerivAt q (z x) x)∧
      (∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*z x+lightB a s x*q x=loadA a K c x*y x):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let W:=axialLightAccel a K c s y q
  let g:=fun x=>loadA a K c x*y x
  have YC:=axial_light_fieldC R
  have QC:=axial_light_slopeC R
  have GC:ContinuousOn g (Ico 0 1):=(loadA_C a K c).continuousOn.mul (YC.mono Ico_subset_Icc_self)
  have Yd:=boundary_derivative (YC.mono Ico_subset_Icc_self) (QC.mono Ico_subset_Icc_self)
    (fun x X=>axial_light_fieldD R X)
  have Gd:HasDerivWithinAt g (loadAD a c 0*y 0+loadA a K c 0*q 0) (Ici 0) 0:=
    (loadA_D a K c 0).hasDerivWithinAt.mul Yd
  have E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*W x+higherB a s 0 x*q x=g x:=by
    intro x X
    simpa [higherB,g,W] using (axial_light_accel_eq (Y:=y) (Q:=q) (s:=s) ha hot X)
  obtain ⟨_,_,L⟩:=higher_horizon_comparison 0 ha hot S (QC.mono Ico_subset_Icc_self) GC
    (fun x X=>axial_light_slopeD ha hot R X) E Gd
  have T:Tendsto W (𝓝[>](0:ℝ)) (𝓝 (axialLightSecondTip a K c s y q)):=by
    convert L using 2
    unfold axialLightSecondTip
    norm_num <;>ring
  have WC:ContinuousOn W (Ioc 0 1):=by
    have B:ContinuousOn (lightB a s) (Ioc 0 1):=by unfold lightB fp;fun_prop
    exact (((loadA_C a K c).continuousOn.mul (YC.mono Ioc_subset_Icc_self)).sub
      (B.mul (QC.mono Ioc_subset_Icc_self))).div
      (fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt) (fun x X=>p_nonzero ha hot X)
  refine ⟨light_fill_continuous WC T,?_,?_⟩
  · intro x X
    unfold axialLightSecond
    rw [if_neg X.1.ne']
    exact axial_light_slopeD ha hot R X
  · intro x X
    unfold axialLightSecond
    rw [if_neg X.1.ne']
    exact axial_light_accel_eq ha hot X

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
