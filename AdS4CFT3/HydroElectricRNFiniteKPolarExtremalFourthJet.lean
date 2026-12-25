import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalHigherControl
/-!
# Actual fourth derivative of the polar extremal master

The differentiated radial equation has damping 4p'+2s. Its
lower forcing contains precisely the binomial coefficients from
three differentiations of the original radial master equation.
This is the derivative order needed because the true polar EF
metric reconstruction itself contains second master derivatives.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extUF (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVDDD K c x*Y x+(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x+
    (3*extVD K c x-4*extPDDD x)*extZ K c s Y x+
    (loadP 3 K c x-6*extPDD x)*extZD K c s Y x
def extUD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (extUF K c s Y x-(4*extPD x+2*s)*extTD K c s Y x)/extP x
def extUFD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extV4 K c x*Y x+4*extVDDD K c x*extLightSlope K c s Y x+
    (6*extVDD K c x-5*extPDDDD x)*extZ K c s Y x+
    (4*extVD K c x-10*extPDDD x)*extZD K c s Y x+
    (loadP 3 K c x-6*extPDD x)*extTD K c s Y x
def extUFDD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extV5 K c x*Y x+5*extV4 K c x*extLightSlope K c s Y x+
    10*extVDDD K c x*extZ K c s Y x+
    (10*extVDD K c x-15*extPDDDD x)*extZD K c s Y x+
    (5*extVD K c x-16*extPDDD x)*extTD K c s Y x+
    (loadP 3 K c x-6*extPDD x)*extUD K c s Y x

lemma ext_U_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*extUD K c s Y x+(4*extPD x+2*s)*extTD K c s Y x=extUF K c s Y x:=by
  unfold extUD
  have p0:extP x≠0:=ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)
  field_simp [p0] <;>ring

lemma ext_U_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extTD K c s Y) (extUD K c s Y x) x:=by
  have PD:=ext_pDD x
  have P:=extPD_actual x
  have FD:=ext_TFD_actual K0 rt S s0 A X
  have TD:=ext_T_actual K0 rt S s0 A X
  have p0:extP x≠0:=ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)
  apply ((FD.fun_sub (((PD.const_mul 3).add_const (2*s)).fun_mul TD)).fun_div P p0).congr_deriv
  unfold extUD extUF extTFD
  have E:=ext_T_equation K c s Y X
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma ext_UFD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extUF K c s Y) (extUFD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have V3:=ext_VDDD K0 rt X'
  have V4:=ext_V4 K0 rt X'
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have P4:HasDerivAt extPDDDD 0 x:=hasDerivAt_const x 72
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  have T:=ext_ZD_actual K0 rt S s0 A X
  have TD:=ext_T_actual K0 rt S s0 A X
  apply ((((V4.fun_mul Q).fun_add (((V3.const_mul 3).fun_sub P4).fun_mul Z)).fun_add
    (((VD.const_mul 3).fun_sub (P3.const_mul 4)).fun_mul T)).fun_add
    ((V.fun_sub (P2.const_mul 6)).fun_mul TD)).congr_deriv
  unfold extUFD
  ring

lemma ext_UFDD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extUFD K c s Y) (extUFDD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have V3:=ext_VDDD K0 rt X'
  have V4:=ext_V4 K0 rt X'
  have V5:=ext_V5 K0 rt X'
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have P4:HasDerivAt extPDDDD 0 x:=hasDerivAt_const x 72
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  have T:=ext_ZD_actual K0 rt S s0 A X
  have TD:=ext_T_actual K0 rt S s0 A X
  have U:=ext_U_actual K0 rt S s0 A X
  apply (((((V5.fun_mul Q).fun_add ((V4.const_mul 4).fun_mul Z)).fun_add
    (((V3.const_mul 6).fun_sub (P4.const_mul 5)).fun_mul T)).fun_add
    (((VD.const_mul 4).fun_sub (P3.const_mul 10)).fun_mul TD)).fun_add
    ((V.fun_sub (P2.const_mul 6)).fun_mul U)).congr_deriv
  unfold extUFDD
  ring

lemma ext_fourth_jet {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ForcedJet 4 s (extTD K c s Y) (extUD K c s Y) (extUF K c s Y)
      (extUFD K c s Y) (extUFDD K c s Y):=
  ⟨fun x X=>ext_U_actual K0 rt S s0 A X,fun x X=>ext_UFD_actual K0 rt S s0 A X,
    fun x X=>ext_UFDD_actual K0 rt S s0 A X,fun x X=>by
      simpa using ext_U_equation K c s Y X⟩

lemma ext_fourth_control {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ForcedControl 4 s (extTD K c s Y) (extUD K c s Y) (extUF K c s Y)
      (extUFD K c s Y) (extUFDD K c s Y):=by
  have B:=ext_lower_bounds K0 rt S s0 A
  have T:=forced_T_bounded (by norm_num:2≤3) S s0 (ext_third_control K0 rt S s0 A)
  have C:=B.v.sub (B.p2.scale 6)
  refine ⟨ext_fourth_jet K0 rt S s0 A,?_,
    forced_Td_weak2 (by norm_num:2≤3) S s0 (ext_third_control K0 rt S s0 A),?_,?_⟩
  · exact (((B.v3.mul B.y).add (((B.v2.scale 3).sub B.p4).mul B.q)).add
      (((B.v1.scale 3).sub (B.p3.scale 4)).mul B.z)).add (C.mul T)
  · exact ((((B.v4.mul B.y).add ((B.v3.scale 4).mul B.q)).add
      (((B.v2.scale 6).sub (B.p4.scale 5)).mul B.z)).add
      (((B.v1.scale 4).sub (B.p3.scale 10)).mul T)).affine C _
  · exact ((((B.v5.mul B.y).add ((B.v4.scale 5).mul B.q)).add
      ((B.v3.scale 10).mul B.z)).add
      (((B.v2.scale 10).sub (B.p4.scale 15)).mul T)).affine2
      ((B.v1.scale 5).sub (B.p3.scale 16)) C _ _

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
