import AdS4CFT3.HydroElectricRNFiniteKThroatHypergeometricODE
import AdS4CFT3.HydroElectricRNFiniteKAdSTwoThroat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Actual generic AdS₂ ingoing wave in the near-extremal RN throat

For F₂=κ R+6R², κ>0, take x=6R/(κ+6R). With μ=2s/κ and
δ(δ−1)=m²L₂² the field is
    ψ=x^(μ/2) (1−x)^δ ₂F₁(δ,δ+μ;1+μ;x).
The true convergent Gauss series, its derivatives and physical
radial canonical momentum are connected here. Removing the
ingoing factor leaves a normalized regular amplitude at R=0.
No UV matching data at the far end of AdS₄ is supplied by this
local throat solution.
-/
noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom

def tipCoord (κ R:ℝ):ℝ:=6*R/(κ+6*R)
def μT (κ:ℝ) (s:ℂ):ℂ:=2*s/(κ:ℂ)
def amp (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  Complex.exp ((μ/2)*(Real.log x:ℂ)+(d:ℂ)*(Real.log (1-x):ℂ))
def logSlope (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  μ/(2*(x:ℂ))-(d:ℂ)/(1-(x:ℂ))
def logSecond (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  -μ/(2*(x:ℂ)^2)-(d:ℂ)/(1-(x:ℂ))^2
def localWave (d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=amp d μ x*series d μ 0 x
def localMomentum (κ d:ℝ) (μ:ℂ) (x:ℝ):ℂ:=
  (κ:ℂ)*(x:ℂ)*amp d μ x*(series d μ 1 x+logSlope d μ x*series d μ 0 x)
def localMass (d:ℝ):ℝ:=d*(d-1)

lemma logSlopeD (d:ℝ) (μ:ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (logSlope d μ) (logSecond d μ x) x:=by
  have v:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  have xu:1-(x:ℂ)≠0:=by
    rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_pos.mpr X.2).ne'
  apply (((hasDerivAt_const x μ).fun_div (v.const_mul 2) (mul_ne_zero (by norm_num) x0)).fun_sub
    ((hasDerivAt_const x (d:ℂ)).fun_div ((hasDerivAt_const x (1:ℂ)).fun_sub v) xu)).congr_deriv
  unfold logSecond;field_simp [x0,xu] <;>ring

lemma ampD (d:ℝ) (μ:ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (amp d μ) (amp d μ x*logSlope d μ x) x:=by
  have a:HasDerivAt (fun y:ℝ=>Real.log y) x⁻¹ x:=Real.hasDerivAt_log X.1.ne'
  have b:=((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).log (sub_pos.mpr X.2).ne'
  apply (((a.ofReal_comp.const_mul (μ/2)).fun_add (b.ofReal_comp.const_mul (d:ℂ))).cexp).congr_deriv
  unfold amp logSlope;push_cast;ring

lemma local_waveD (d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (localWave d μ) (amp d μ x*(series d μ 1 x+logSlope d μ x*series d μ 0 x)) x:=by
  have X1:|x|<1:=by simpa [abs_of_pos X.1] using X.2
  apply ((ampD d μ X).fun_mul (actual_series_derivative d M 0 X1)).congr_deriv
  ring

lemma local_momentumD (κ d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (localMomentum κ d μ)
      ((κ:ℂ)*(μ^2/(4*(x:ℂ))+(localMass d:ℂ)/(1-(x:ℂ))^2)*localWave d μ x) x:=by
  have X1:|x|<1:=by simpa [abs_of_pos X.1] using X.2
  have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  have xu:1-(x:ℂ)≠0:=by rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_pos.mpr X.2).ne'
  have first:=actual_series_derivative d M 0 X1
  have second:=actual_series_derivative d M 1 X1
  have a:=ampD d μ X
  have j:=logSlopeD d μ X
  have u:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply ((((u.const_mul (κ:ℂ)).fun_mul a).fun_mul
    (second.fun_add (j.fun_mul first)))).congr_deriv
  have e:=actual_gauss_equation d M X1
  unfold logSlope logSecond localMass localWave
  push_cast
  field_simp [x0,xu]
  linear_combination (norm:=ring) 16*(κ:ℂ)*amp d μ x*(1-(x:ℂ))*(x:ℂ)*e

lemma tipCoord_range {κ R:ℝ} (K:0<κ) (H:0<R):tipCoord κ R∈Ioo 0 1:=by
  unfold tipCoord;constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)

lemma tipCoordD {κ R:ℝ} (K:0<κ) (H:0<R):
    HasDerivAt (tipCoord κ) (6*κ/(κ+6*R)^2) R:=by
  apply (((hasDerivAt_id' R).const_mul 6).fun_div
    (((hasDerivAt_id' R).const_mul 6).const_add κ) (by positivity:κ+6*R≠0)).congr_deriv
  field_simp [show κ+6*R≠0 by positivity] <;>ring

lemma tipCoord_metric {κ R:ℝ} (K:0<κ) (H:0<R):
    F2 κ R*(6*κ/(κ+6*R)^2)=κ*tipCoord κ R ∧
      (1-tipCoord κ R)^2=κ^2/(κ+6*R)^2:=by
  unfold F2 tipCoord;constructor <;>field_simp [show κ+6*R≠0 by positivity] <;>ring

lemma μT_causal {κ:ℝ} {s:ℂ} (K:0<κ) (S:0≤s.re):0≤(μT κ s).re:=by
  unfold μT;rw [div_eq_mul_inv,←ofReal_inv]
  simp [Complex.mul_re];positivity

def radialWave (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:=localWave d (μT κ s) (tipCoord κ R)
def radialMomentum (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:=localMomentum κ d (μT κ s) (tipCoord κ R)

theorem actual_generic_throat {κ R:ℝ} (K:0<κ) (H:0<R) (d:ℝ) {s:ℂ} (S:0≤s.re):
    HasDerivAt (radialWave κ d s) (radialMomentum κ d s R/(F2 κ R:ℂ)) R ∧
    HasDerivAt (radialMomentum κ d s)
      ((s^2/(F2 κ R:ℂ)+6*(localMass d:ℂ))*radialWave κ d s R) R:=by
  have X:=tipCoord_range K H
  have D:=tipCoordD K H
  have M:=μT_causal K S
  have F0:(F2 κ R:ℂ)≠0:=ofReal_ne_zero.mpr (F2_pos K.le H).ne'
  have κ0:(κ:ℂ)≠0:=ofReal_ne_zero.mpr K.ne'
  have x0:(tipCoord κ R:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  have xu:1-(tipCoord κ R:ℂ)≠0:=by rw [←ofReal_one,←ofReal_sub];exact ofReal_ne_zero.mpr (sub_pos.mpr X.2).ne'
  have p:=congrArg (fun v:ℝ=>(v:ℂ)) (tipCoord_metric K H).1
  have q:=congrArg (fun v:ℝ=>(v:ℂ)) (tipCoord_metric K H).2
  push_cast at p q
  constructor
  · apply ((local_waveD d M X).scomp R D).congr_deriv
    unfold radialMomentum localMomentum
    simp only [Complex.real_smul];push_cast
    apply (mul_right_cancel₀ F0)
    rw [div_mul_cancel₀ _ F0]
    linear_combination (norm:=ring) p*amp d (μT κ s) (tipCoord κ R)*
      (series d (μT κ s) 1 (tipCoord κ R)+logSlope d (μT κ s) (tipCoord κ R)*series d (μT κ s) 0 (tipCoord κ R))
  · apply ((local_momentumD κ d M X).scomp R D).congr_deriv
    unfold radialWave μT tipCoord F2
    simp only [Complex.real_smul];push_cast
    have r0:(R:ℂ)≠0:=ofReal_ne_zero.mpr H.ne'
    have b0:(κ:ℂ)+6*(R:ℂ)≠0:=by rw [←ofReal_ofNat,←ofReal_mul,←ofReal_add];exact ofReal_ne_zero.mpr (by positivity:κ+6*R≠0)
    field_simp [κ0,r0,b0]
    ring

def regularAmplitude (κ d:ℝ) (s:ℂ) (R:ℝ):ℂ:=
  Complex.exp ((d:ℂ)*(Real.log (1-tipCoord κ R):ℂ))*series d (μT κ s) 0 (tipCoord κ R)

theorem regularAmplitude_tip {κ:ℝ} (K:0<κ) (d:ℝ) {s:ℂ} (S:0≤s.re):
    Tendsto (regularAmplitude κ d s) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (tipCoord κ) 0:=by
    unfold tipCoord
    have h:ContinuousAt (fun x:ℝ=>κ+6*x) 0:=by fun_prop
    exact (show ContinuousAt (fun x:ℝ=>6*x) 0 by fun_prop).div h (show κ+6*0≠0 by simpa using K.ne')
  have z:tipCoord κ 0=0:=by simp [tipCoord]
  have Y:Tendsto (tipCoord κ) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have Q:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rwa [z] at Q
  have A:ContinuousAt (fun x:ℝ=>Complex.exp ((d:ℂ)*(Real.log (1-x):ℂ))) 0:=by
    have h:ContinuousAt (fun x:ℝ=>Real.log (1-x)) 0:=(show ContinuousAt (fun x:ℝ=>1-x) 0 by fun_prop).log (show (1:ℝ)-0≠0 by norm_num)
    exact ((h.ofReal.const_mul (d:ℂ)).cexp)
  have B:=actual_series_derivative d (μT_causal K S) 0 (x:=0) (by norm_num)
  have L:=((A.tendsto.mul B.continuousAt.tendsto).comp Y)
  change Tendsto (fun R=>Complex.exp ((d:ℂ)*(Real.log (1-tipCoord κ R):ℝ))*series d (μT κ s) 0 (tipCoord κ R)) _ _
  simpa [hypergeom_tip,Function.comp_def] using L

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom
