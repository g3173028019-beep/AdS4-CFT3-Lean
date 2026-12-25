import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalForcedFinal
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondLimit
/-!
# Actual third differentiated extremal master jet

The genuine third derivative is the already constructed extZD.
Its forcing is the derivative of the second forcing minus 2p'' Z,
and its undifferentiated lower variables now converge at the tip.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_load_smooth_order {K c x:ℝ} (m:ℕ)
    (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    ContDiffAt ℝ m (loadP 3 K c) x:=by
  have H:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt
    (show 1-x∈Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr X.2,sub_le_self _ X.1⟩)
  have n:denom K c (1-x)≠0:=(H.1.trans_le H.2).ne'
  have C:ContDiffAt ℝ m (fun y:ℝ=>potential 3 K c (1-y)) x:=by
    unfold potential denom f fp
    fun_prop (disch:= first | exact n | exact pow_ne_zero 2 n)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x C

def extV4 (K c:ℝ) (x:ℝ):ℂ:=deriv (extVDDD K c) x
def extV5 (K c:ℝ) (x:ℝ):ℂ:=deriv (extV4 K c) x
lemma ext_V4 {K c x:ℝ} (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    HasDerivAt (extVDDD K c) (extV4 K c x) x:=
  ((((((ext_load_smooth_order 4 K0 rt X).derivWithin (m:=3) (by norm_num)).derivWithin
    (m:=2) (by norm_num)).derivWithin (m:=1) (by norm_num)).differentiableAt
    (by norm_num))).hasDerivAt
lemma ext_V5 {K c x:ℝ} (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    HasDerivAt (extV4 K c) (extV5 K c x) x:=
  (((((((ext_load_smooth_order 5 K0 rt X).derivWithin (m:=4) (by norm_num)).derivWithin
    (m:=3) (by norm_num)).derivWithin (m:=2) (by norm_num)).derivWithin
    (m:=1) (by norm_num)).differentiableAt (by norm_num))).hasDerivAt

def extTF (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVDD K c x*Y x+(2*extVD K c x-extPDDD x)*extLightSlope K c s Y x+
    (loadP 3 K c x-3*extPDD x)*extZ K c s Y x
def extTD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (extTF K c s Y x-(3*extPD x+2*s)*extZD K c s Y x)/extP x
def extTFD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVDDD K c x*Y x+(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x+
    (3*extVD K c x-4*extPDDD x)*extZ K c s Y x+
    (loadP 3 K c x-3*extPDD x)*extZD K c s Y x
def extTFDD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extV4 K c x*Y x+4*extVDDD K c x*extLightSlope K c s Y x+
    (6*extVDD K c x-5*extPDDDD x)*extZ K c s Y x+
    (4*extVD K c x-7*extPDDD x)*extZD K c s Y x+
    (loadP 3 K c x-3*extPDD x)*extTD K c s Y x

lemma ext_T_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*extTD K c s Y x+(3*extPD x+2*s)*extZD K c s Y x=extTF K c s Y x:=by
  unfold extTD
  have p0:extP x≠0:=ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)
  field_simp [p0] <;>ring

lemma ext_T_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZD K c s Y) (extTD K c s Y x) x:=by
  have PD:=ext_pDD x
  have P:=extPD_actual x
  have FD:=ext_ZFD_actual K0 rt S s0 A X
  have ZD:=ext_ZD_actual K0 rt S s0 A X
  have p0:extP x≠0:=ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)
  apply ((FD.fun_sub (((PD.const_mul 2).add_const (2*s)).fun_mul ZD)).fun_div P p0).congr_deriv
  unfold extTD extTF extZFD
  have E:=ext_ZD_equation K c s Y X
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma ext_TFD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extTF K c s Y) (extTFD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have VDD:=ext_VDDD K0 rt X'
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  have T:=ext_ZD_actual K0 rt S s0 A X
  apply (((VDD.fun_mul Q).fun_add (((VD.const_mul 2).fun_sub P3).fun_mul Z)).fun_add
    ((V.fun_sub (P2.const_mul 3)).fun_mul T)).congr_deriv
  unfold extTFD
  ring

lemma ext_TFDD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extTFD K c s Y) (extTFDD K c s Y x) x:=by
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
    ((V.fun_sub (P2.const_mul 3)).fun_mul TD)).congr_deriv
  unfold extTFDD
  ring

lemma ext_third_jet {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ForcedJet 3 s (extZD K c s Y) (extTD K c s Y) (extTF K c s Y)
      (extTFD K c s Y) (extTFDD K c s Y):=
  ⟨fun x X=>ext_T_actual K0 rt S s0 A X,fun x X=>ext_TFD_actual K0 rt S s0 A X,
    fun x X=>ext_TFDD_actual K0 rt S s0 A X,fun x X=>by
      simpa using ext_T_equation K c s Y X⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
