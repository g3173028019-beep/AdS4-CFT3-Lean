import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverse
/-!
# Actual second extremal light derivative and its differentiated equation

For the true extremal incoming solution let Q=Y' and Z=Q'.
The differentiated radial equation is
  p Z' + (2p'+2s)Z = V'Y+(V-p'')Q.
This is the genuine next derivative, not a formal horizon jet.
Its singular damping is controlled by an exact weighted p²
primitive in the next step.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extP (x:ℝ):ℂ:=(p 3 x:ℂ)
def extPDDD (x:ℝ):ℂ:=24-72*(1-(x:ℂ))
def extPDDDD (_:ℝ):ℂ:=72

lemma extPD_actual (x:ℝ):HasDerivAt extP (extPD x) x:=(pD 3 x).ofReal_comp
lemma ext_pDDD (x:ℝ):HasDerivAt extPDD (extPDDD x) x:=by
  have z:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  have r:=z.const_sub (1:ℂ)
  apply ((r.const_mul (-24)).fun_add ((r.fun_pow 2).const_mul 36)).congr_deriv
  unfold extPDDD;ring
lemma ext_pDDDD (x:ℝ):HasDerivAt extPDDD (extPDDDD x) x:=by
  have z:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply ((((z.const_sub (1:ℂ)).const_mul 72).const_sub 24)).congr_deriv
  unfold extPDDDD
  ring

def extZ (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (extF K c Y x-(extPD x+2*s)*extLightSlope K c s Y x)/extP x
def extZF (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVD K c x*Y x+(loadP 3 K c x-extPDD x)*extLightSlope K c s Y x
def extZD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (extZF K c s Y x-(2*extPD x+2*s)*extZ K c s Y x)/extP x

lemma ext_Z_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extLightSlope K c s Y) (extZ K c s Y x) x:=by
  apply (ext_light_slopeD K0 rt S A X).congr_deriv
  unfold extZ extPD extP extF
  ring

lemma ext_Z_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*extZ K c s Y x+(extPD x+2*s)*extLightSlope K c s Y x=extF K c Y x:=by
  unfold extZ extP
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

lemma ext_ZD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZ K c s Y) (extZD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have P:=extPD_actual x
  have PD:=ext_pDD x
  have V:=ext_VD K0 rt X'
  have D:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((((V.fun_mul D).fun_sub ((PD.add_const (2*s)).fun_mul Z)).fun_div P p0)).congr_deriv
  unfold extZD extZF
  have E:=ext_Z_equation K c s Y X
  unfold extF at E
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma ext_ZD_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*extZD K c s Y x+(2*extPD x+2*s)*extZ K c s Y x=extZF K c s Y x:=by
  unfold extZD extP
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

def extZFD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVDD K c x*Y x+(2*extVD K c x-extPDDD x)*extLightSlope K c s Y x+
    (loadP 3 K c x-extPDD x)*extZ K c s Y x

lemma ext_ZFD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZF K c s Y) (extZFD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have PD:=ext_pDDD x
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  apply ((VD.fun_mul Q).fun_add ((V.fun_sub PD).fun_mul Z)).congr_deriv
  unfold extZFD
  ring

def extVDDD (K c:ℝ) (x:ℝ):ℂ:=deriv (extVDD K c) x
lemma ext_VDDD {K c x:ℝ} (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    HasDerivAt (extVDD K c) (extVDDD K c x) x:=
  (((((ext_load_smooth K0 rt X).derivWithin (m:=2) (by norm_num)).derivWithin
    (m:=1) (by norm_num)).differentiableAt (by norm_num))).hasDerivAt

def extZFDD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extVDDD K c x*Y x+(3*extVDD K c x-extPDDDD x)*extLightSlope K c s Y x+
    (3*extVD K c x-2*extPDDD x)*extZ K c s Y x+
    (loadP 3 K c x-extPDD x)*extZD K c s Y x

lemma ext_ZFDD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZFD K c s Y) (extZFDD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have VDD:=ext_VDDD K0 rt X'
  have PD:=ext_pDDD x
  have PDD:=ext_pDDDD x
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have Z:=ext_Z_actual K0 rt S A X
  have ZD:=ext_ZD_actual K0 rt S s0 A X
  apply (((VDD.fun_mul Q).fun_add (((VD.const_mul 2).fun_sub PDD).fun_mul Z)).fun_add
    ((V.fun_sub PD).fun_mul ZD)).congr_deriv
  unfold extZFDD
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
