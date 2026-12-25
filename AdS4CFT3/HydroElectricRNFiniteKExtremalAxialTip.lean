import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialUV
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondNorms
/-!
# Genuine regular axial first derivative at extremality

The axial polynomial load needs no rational denominator or
positive K. The compact causal incoming solution nevertheless
lives at a double-zero horizon. Two weighted primitives
prove the actual first derivative converges, including at
nonzero real frequency where the phase has no decay.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open AdS4CFT3.Scalar.Thermal Jost
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialVD (c x:ℝ):ℂ:=(c:ℂ)-24*(1-(x:ℂ))
def axialF (K c:ℝ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=load 3 K c x*Y x
def axialG (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*axialF K c Y x+extP x*axialVD c x*Y x+load 3 K c x*axialJ K c s Y x
def axialR1 (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x*axialF K c Y x-2*s*axialJ K c s Y x)
def axialGD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPDD x*axialF K c Y x+2*extPD x*axialVD c x*Y x+
    extPD x*load 3 K c x*axialQ K c s Y x+24*extP x*Y x+
    2*axialVD c x*axialJ K c s Y x+
    load 3 K c x*(axialF K c Y x-2*s*axialQ K c s Y x)
def axialR2 (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x*axialG K c s Y x)-2*s*axialR1 K c s Y x
def axialG2 (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*axialG K c s Y x+extP x*axialGD K c s Y x

lemma axial_VD (K c x:ℝ):HasDerivAt (load 3 K c) (axialVD c x) x:=by
  have R:HasDerivAt (fun y:ℝ=>(1-(y:ℂ))) (-1) x:=
    Complex.ofRealCLM.hasDerivAt.const_sub 1
  have D:=(((R.const_mul (-(c:ℂ))).fun_add ((R.fun_pow 2).const_mul 12)).const_add (K:ℂ))
  apply (D.congr_of_eventuallyEq (Eventually.of_forall (fun y=>by unfold load V;push_cast;ring))).congr_deriv
  unfold axialVD;ring
lemma axial_VDD (c x:ℝ):HasDerivAt (axialVD c) 24 x:=by
  have R:HasDerivAt (fun y:ℝ=>(1-(y:ℂ))) (-1) x:=
    Complex.ofRealCLM.hasDerivAt.const_sub 1
  apply ((R.const_mul 24).const_sub (c:ℂ)).congr_deriv
  norm_num

lemma axial_pQ (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*axialQ K c s Y x=axialJ K c s Y x:=by
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  change extP x*(axialJ K c s Y x/extP x)=_
  field_simp [p0]

lemma axial_R1D {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):HasDerivAt (axialR1 K c s Y) (w 3 s x*axialG K c s Y x) x:=by
  have P:=extPD_actual x
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have F:HasDerivAt (axialF K c Y) _ x:=(axial_VD K c x).fun_mul (axial_YD S s0 A X)
  have J:=axial_JD S A X
  apply (W.fun_mul ((P.fun_mul F).fun_sub (J.const_mul (2*s)))).congr_deriv
  rw [Complex.ofReal_inv]
  unfold axialG axialF
  have n:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  simp only [axialQ,←show (p 3 x:ℂ)=extP x from rfl]
  field_simp [show (p 3 x:ℂ)≠0 from n,n] <;>ring

lemma axial_GD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):HasDerivAt (axialG K c s Y) (axialGD K c s Y x) x:=by
  have P:=extPD_actual x
  have PD:=ext_pDD x
  have V:=axial_VD K c x
  have VD:=axial_VDD c x
  have Q:=axial_YD S s0 A X
  have J:=axial_JD S A X
  apply (((PD.fun_mul (V.fun_mul Q)).fun_add ((P.fun_mul VD).fun_mul Q)).fun_add
    (V.fun_mul J)).congr_deriv
  unfold axialGD axialF
  linear_combination (norm:=ring) axialVD c x*axial_pQ K c s Y X

lemma axial_R2D {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):HasDerivAt (axialR2 K c s Y) (w 3 s x*axialG2 K c s Y x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have G:=axial_GD_actual S s0 A X
  have R:=axial_R1D S s0 A X
  apply ((W.fun_mul (P.fun_mul G)).fun_sub (R.const_mul (2*s))).congr_deriv
  unfold axialG2
  rw [Complex.ofReal_inv]
  change w 3 s x*(2*s*(extP x)⁻¹)*(extP x*axialG K c s Y x)+
    w 3 s x*(extPD x*axialG K c s Y x+extP x*axialGD K c s Y x)-
      2*s*(w 3 s x*axialG K c s Y x)=_
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  field_simp [p0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
