import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondJet
/-!
# Exact weighted primitive of the true second light derivative

For Z=Y'' the differentiated equation has damping 2p'+2s.
Its exact integrating factor is w p². Integrating by parts
twice, without taking a limit of the oscillating w, gives
residuals whose derivatives are w times explicit smooth
forcing expressions. The two endpoint limits follow from
the original indicial slope and the equation itself.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extZWeighted (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x)^2*extZ K c s Y x
def extZResidual (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*((extP x)^2*extZF K c s Y x)-2*s*extZWeighted K c s Y x
def extZSource (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  2*extP x*extPD x*extZF K c s Y x+(extP x)^2*extZFD K c s Y x

lemma ext_ZWeightedD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZWeighted K c s Y) (w 3 s x*extP x*extZF K c s Y x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have Z:=ext_ZD_actual K0 rt S s0 A X
  apply (((W.fun_mul (P.fun_pow 2)).fun_mul Z)).congr_deriv
  have E:=ext_ZD_equation K c s Y X
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [Complex.ofReal_inv]
  change (w 3 s x*(2*s*(extP x)⁻¹)*(extP x)^2+w 3 s x*(2*extP x*extPD x))*
    extZ K c s Y x+(w 3 s x*(extP x)^2)*extZD K c s Y x=_
  field_simp [p0]
  linear_combination (norm:=ring) w 3 s x*E

lemma ext_ZResidualD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZResidual K c s Y) (w 3 s x*extZSource K c s Y x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have F:=ext_ZFD_actual K0 rt S s0 A X
  have R:=ext_ZWeightedD K0 rt S s0 A X
  apply ((W.fun_mul ((P.fun_pow 2).fun_mul F)).fun_sub (R.const_mul (2*s))).congr_deriv
  unfold extZSource extP
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

def extZSourceD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (2*(extPD x)^2+2*extP x*extPDD x)*extZF K c s Y x+
    4*extP x*extPD x*extZFD K c s Y x+(extP x)^2*extZFDD K c s Y x

lemma ext_ZSourceD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZSource K c s Y) (extZSourceD K c s Y x) x:=by
  have P:=extPD_actual x
  have PD:=ext_pDD x
  have F:=ext_ZFD_actual K0 rt S s0 A X
  have FD:=ext_ZFDD_actual K0 rt S s0 A X
  apply (((((P.const_mul 2).fun_mul PD).fun_mul F)).fun_add ((P.fun_pow 2).fun_mul FD)).congr_deriv
  unfold extZSourceD
  ring

def extZResidual2 (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x*extZSource K c s Y x)-2*s*extZResidual K c s Y x
def extZSource2 (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*extZSource K c s Y x+extP x*extZSourceD K c s Y x

lemma ext_ZResidual2D {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extZResidual2 K c s Y) (w 3 s x*extZSource2 K c s Y x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have F:=ext_ZSourceD_actual K0 rt S s0 A X
  apply ((W.fun_mul (P.fun_mul F)).fun_sub ((ext_ZResidualD K0 rt S s0 A X).const_mul (2*s))).congr_deriv
  unfold extZSource2 extP
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
