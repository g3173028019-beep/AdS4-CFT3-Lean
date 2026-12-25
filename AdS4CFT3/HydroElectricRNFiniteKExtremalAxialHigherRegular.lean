import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialThirdJet
/-!
# Actual strong third-order axial extremal radial master

The genuine compact second and third limits extend the
actual original ordinary radial derivatives of every strong
RegularEF master on the closed extremal exterior. This is
the exact derivative order needed by the transverse EF
metric readout involving Y'.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialOriginalSecondRaw (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  ((V 3 K c u:ℂ)*Y u-((fp 3 u:ℂ)-2*s)*D u)/(f 3 u:ℂ)
def axialOriginalSecond (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  if u=1 then axialSecondValue K c s (Y 1) else axialOriginalSecondRaw K c s Y D u
def axialOriginalThird (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  if u=1 then -axialThirdValue K c s (Y 1) else
    (-axialVD c (1-u)*Y u+((V 3 K c u:ℂ)-extPDD (1-u))*D u-
      (2*(fp 3 u:ℂ)-2*s)*axialOriginalSecond K c s Y D u)/(f 3 u:ℂ)

lemma axial_inverse_Q_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re)
    (A:RegularEF 3 K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    axialQ K c s (regularLight Y) x=regularLightSlope D x:=by
  unfold axialQ
  rw [←axial_regularJ_eq_inner S A X,regularJ]
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)]

lemma axial_inverse_Z_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re)
    (A:RegularEF 3 K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    axialZ K c s (regularLight Y) (1-u)=axialOriginalSecond K c s Y D u:=by
  have X:=reverse_chart_open U
  unfold axialOriginalSecond axialOriginalSecondRaw axialZ axialF extP extPD
  rw [if_neg U.2.ne,axial_inverse_Q_eq S A X,ext_reverse_radial]
  unfold regularLight regularLightSlope load
  rw [compactExtend_eq _ ⟨X.1.le,X.2.le⟩,show 1-(1-u)=u by ring]
  ring

lemma axial_inverse_W_eq {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re)
    (A:RegularEF 3 K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    -axialW K c s (regularLight Y) (1-u)=axialOriginalThird K c s Y D u:=by
  have X:=reverse_chart_open U
  unfold axialOriginalThird axialW axialZF extP extPD
  rw [if_neg U.2.ne,axial_inverse_Q_eq S A X,axial_inverse_Z_eq S A U,ext_reverse_radial]
  unfold regularLight regularLightSlope load
  rw [compactExtend_eq _ ⟨X.1.le,X.2.le⟩,show 1-(1-u)=u by ring]
  ring

lemma axial_original_second_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D):
    Tendsto (axialOriginalSecond K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (axialOriginalSecond K c s Y D 1)):=by
  have B:=axial_arbitrary_regular_single S s0 A
  have T:=(axial_second_limit S s0 B).comp distance_tip
  rw [show axialOriginalSecond K c s Y D 1=axialSecondValue K c s (Y 1) by simp [axialOriginalSecond]]
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  exact axial_inverse_Z_eq S A U

lemma axial_original_third_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D):
    Tendsto (axialOriginalThird K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (axialOriginalThird K c s Y D 1)):=by
  have B:=axial_arbitrary_regular_single S s0 A
  have T:=((axial_third_limit S s0 B).comp distance_tip).neg
  rw [show axialOriginalThird K c s Y D 1= -axialThirdValue K c s (Y 1) by simp [axialOriginalThird]]
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  exact axial_inverse_W_eq S A U

lemma right_endpoint_filled_cont {F G:ℝ→ℂ}
    (E:∀u∈Ico (0:ℝ) 1,F u=G u)
    (L:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F 1)))
    (C:ContinuousOn G (Ico 0 1)):ContinuousOn F (Icc 0 1):=by
  intro u U
  rcases U.2.eq_or_lt with h|h
  · subst u
    exact (continuousWithinAt_Iio_iff_Iic.mp L).mono Icc_subset_Iic_self
  · have N:Ico (0:ℝ) 1∈𝓝[Icc 0 1] u:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h),self_mem_nhdsWithin] with x X V
      exact ⟨V.1,X⟩
    have eq:F=ᶠ[𝓝[Icc (0:ℝ) 1]u]G:=by filter_upwards [N] with x X using E x X
    exact (C u ⟨U.1,h⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq eq (E u ⟨U.1,h⟩)

structure AxialThirdRegular (K c:ℝ) (s:ℂ) (Y D Z T:ℝ→ℂ):Prop where
  base:RegularEF 3 K c s Y D
  secondC:ContinuousOn Z (Icc 0 1)
  thirdC:ContinuousOn T (Icc 0 1)
  secondD:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u
  thirdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Z (T u) u

theorem axial_extremal_third_regular {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:RegularEF 3 K c s Y D):
    AxialThirdRegular K c s Y D (axialOriginalSecond K c s Y D) (axialOriginalThird K c s Y D):=by
  have V:ContinuousOn (fun u:ℝ=>(V 3 K c u:ℂ)) (Ico 0 1):=by unfold V;fun_prop
  have P:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Ico 0 1):=fun u _=>
    (fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have PD:ContinuousOn (fun u:ℝ=>(fp 3 u:ℂ)) (Ico 0 1):=by unfold fp;fun_prop
  have p0:∀u∈Ico (0:ℝ) 1,(f 3 u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (ext_f_pos U).ne'
  have raw2:ContinuousOn (axialOriginalSecondRaw K c s Y D) (Ico 0 1):=
    ((V.mul (A.fieldC.mono Ico_subset_Icc_self)).sub
      ((PD.sub continuousOn_const).mul (A.slopeC.mono Ico_subset_Icc_self))).div P p0
  have ZC:=right_endpoint_filled_cont (F:=axialOriginalSecond K c s Y D)
    (fun u U=>if_neg U.2.ne) (axial_original_second_tip S s0 A) raw2
  have VD:ContinuousOn (fun u:ℝ=>axialVD c (1-u)) (Ico 0 1):=by unfold axialVD;fun_prop
  have PDD:ContinuousOn (fun u:ℝ=>extPDD (1-u)) (Ico 0 1):=by unfold extPDD;fun_prop
  have TC:ContinuousOn (axialOriginalThird K c s Y D) (Icc 0 1):=by
    apply right_endpoint_filled_cont (fun u U=>if_neg U.2.ne) (axial_original_third_tip S s0 A)
    exact (((VD.neg.mul (A.fieldC.mono Ico_subset_Icc_self)).add
      ((V.sub PDD).mul (A.slopeC.mono Ico_subset_Icc_self))).sub
      (((PD.const_mul 2).sub continuousOn_const).mul (ZC.mono Ico_subset_Icc_self))).div P p0
  have B:=axial_arbitrary_regular_single S s0 A
  refine ⟨A,ZC,TC,?_,?_⟩
  · intro u U
    obtain ⟨D2,_,E,L⟩:=A.equation u U
    apply E.congr_deriv
    unfold axialOriginalSecond axialOriginalSecondRaw
    rw [if_neg U.2.ne]
    apply (eq_div_iff (p0 u ⟨U.1.le,U.2⟩)).mpr
    linear_combination (norm:=ring) L
  · intro u U
    have X:=reverse_chart_open U
    have r:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=Polar.reverseD u
    have D:= (axial_W_actual S s0 B X).scomp u r
    apply (D.congr_of_eventuallyEq ?_).congr_deriv
    · simpa [Complex.real_smul] using axial_inverse_W_eq S A U
    · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
      exact (axial_inverse_Z_eq S A X).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
