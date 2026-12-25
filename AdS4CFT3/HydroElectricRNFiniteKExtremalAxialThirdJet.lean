import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherControl
/-!
# Actual third strong axial derivative at the extremal horizon

The differentiated polynomial load leaves only two terms
in the derivative of the third forcing. The exact arbitrary
order weighted estimate gives its genuine third ordinary
radial derivative limit, sufficient for the C² EF transverse
metric readout containing the first invariant derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialWF (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  24*Y x+(2*axialVD c x-extPDDD x)*axialQ K c s Y x+
    (load 3 K c x-3*extPDD x)*axialZ K c s Y x
def axialU (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (axialWF K c s Y x-(3*extPD x+2*s)*axialW K c s Y x)/extP x
def axialWFD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (3*axialVD c x-4*extPDDD x)*axialZ K c s Y x+
    (load 3 K c x-3*extPDD x)*axialW K c s Y x
def axialWFDD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  -216*axialZ K c s Y x+(4*axialVD c x-7*extPDDD x)*axialW K c s Y x+
    (load 3 K c x-3*extPDD x)*axialU K c s Y x

lemma axial_U_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialW K c s Y) (axialU K c s Y x) x:=by
  have PD:=ext_pDD x
  have P:=extPD_actual x
  have FD:=axial_ZFD_actual S s0 A X
  have W:=axial_W_actual S s0 A X
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((FD.fun_sub (((PD.const_mul 2).add_const (2*s)).fun_mul W)).fun_div P p0).congr_deriv
  unfold axialU axialWF axialZFD
  have E:=axial_W_equation K c s Y X
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma axial_U_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*axialU K c s Y x+(3*extPD x+2*s)*axialW K c s Y x=axialWF K c s Y x:=by
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  unfold axialU;field_simp [p0] <;>ring

lemma axial_WFD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialWF K c s Y) (axialWFD K c s Y x) x:=by
  have V:=axial_VD K c x
  have VD:=axial_VDD c x
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have Q:=axial_YD S s0 A X
  have Z:=axial_Z_actual S A X
  have W:=axial_W_actual S s0 A X
  apply (((Q.const_mul 24).fun_add (((VD.const_mul 2).fun_sub P3).fun_mul Z)).fun_add
    ((V.fun_sub (P2.const_mul 3)).fun_mul W)).congr_deriv
  unfold axialWFD extPDDDD
  ring

lemma axial_WFDD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialWFD K c s Y) (axialWFDD K c s Y x) x:=by
  have V:=axial_VD K c x
  have VD:=axial_VDD c x
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have W:=axial_W_actual S s0 A X
  have U:=axial_U_actual S s0 A X
  apply ((((VD.const_mul 3).fun_sub (P3.const_mul 4)).fun_mul W).fun_add
    ((V.fun_sub (P2.const_mul 3)).fun_mul U)).congr_deriv
  unfold axialWFDD extPDDDD
  ring

lemma axial_third_jet {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ForcedJet 3 s (axialW K c s Y) (axialU K c s Y) (axialWF K c s Y)
      (axialWFD K c s Y) (axialWFDD K c s Y):=
  ⟨fun x X=>axial_U_actual S s0 A X,fun x X=>axial_WFD_actual S s0 A X,
    fun x X=>axial_WFDD_actual S s0 A X,fun x X=>by simpa using axial_U_equation K c s Y X⟩

lemma axial_third_control {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ForcedControl 3 s (axialW K c s Y) (axialU K c s Y) (axialWF K c s Y)
      (axialWFD K c s Y) (axialWFDD K c s Y):=by
  have B:=axial_lower_bounds S s0 A
  have Z:RadialBound (axialZ K c s Y):=forced_T_bounded (by norm_num:2≤2) S s0 (axial_second_control S s0 A)
  have C:=B.v.sub (B.p2.scale 3)
  refine ⟨axial_third_jet S s0 A,?_,forced_Td_weak2 (by norm_num:2≤2) S s0 (axial_second_control S s0 A),?_,?_⟩
  · exact ((B.y.scale 24).add (((B.v1.scale 2).sub B.p3).mul B.q)).add (C.mul Z)
  · exact (((B.v1.scale 3).sub (B.p3.scale 4)).mul Z).affine C _
  · exact (Z.scale (-216)).affine2 ((B.v1.scale 4).sub (B.p3.scale 7)) C _ _

def axialThirdValue (K c:ℝ) (s H:ℂ):ℂ:=
  (24*H+(2*axialVD c 0-extPDDD 0)*(load 3 K c 0*H/(2*s))+
    (load 3 K c 0-3*extPDD 0)*axialSecondValue K c s H)/(2*s)

theorem axial_third_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialW K c s Y) (𝓝[>](0:ℝ)) (𝓝 (axialThirdValue K c s H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q:=axial_horizon_slope_limit S s0 A
  have Z:=axial_second_limit S s0 A
  have V:=(axial_VD K c 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V1:=(axial_VDD c 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P2:=(ext_pDDD 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P3:=(ext_pDDDD 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact forced_extremal_limit (by norm_num:2≤3) S s0 (axial_third_control S s0 A)
    (((Y0.const_mul 24).add (((V1.const_mul 2).sub P3).mul Q)).add ((V.sub (P2.const_mul 3)).mul Z))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
