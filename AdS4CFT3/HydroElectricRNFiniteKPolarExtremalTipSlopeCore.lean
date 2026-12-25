import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-!
# First extremal horizon integration by parts

Let J=pY', F=VY and G=(pF)'=p'F+pV'Y+VJ.
The true differential equation gives (w(pF−2sJ))'=wG.
Although Y' initially has only the weak O(1/x) estimate,
G is already O(x). A weighted primitive estimate and the
double-zero lower bound on p therefore prove Y' is bounded
at the extremal horizon even for purely imaginary nonzero s.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open AdS4CFT3.Scalar.Thermal Jost
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_load_smooth {K c x:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    ContDiffAt ℝ 3 (loadP 3 K c) x:=by
  have H:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show 1-x∈Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr X.2,sub_le_self _ X.1⟩)
  have n:denom K c (1-x)≠0:=(H.1.trans_le H.2).ne'
  have C:ContDiffAt ℝ 3 (fun y:ℝ=>potential 3 K c (1-y)) x:=by
    unfold potential denom f fp
    fun_prop (disch:= first | exact n | exact pow_ne_zero 2 n)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x C

def extVD (K c:ℝ) (x:ℝ):ℂ:=deriv (loadP 3 K c) x
def extVDD (K c:ℝ) (x:ℝ):ℂ:=deriv (extVD K c) x

lemma ext_VD {K c x:ℝ} (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    HasDerivAt (loadP 3 K c) (extVD K c x) x:=
  ((ext_load_smooth K0 rt X).differentiableAt (by norm_num)).hasDerivAt
lemma ext_VDD {K c x:ℝ} (K0:0<K) (rt:rootEq 3 K c) (X:x∈Icc 0 1):
    HasDerivAt (extVD K c) (extVDD K c x) x:=
  ((((ext_load_smooth K0 rt X).derivWithin (m:=2) (by norm_num)).differentiableAt
    (by norm_num))).hasDerivAt

def extF (K c:ℝ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=loadP 3 K c x*Y x
def extG (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  -(fp 3 (1-x):ℂ)*extF K c Y x
    +(p 3 x:ℂ)*extVD K c x*Y x
    +loadP 3 K c x*extLightMomentum K c s Y x

def extFirstResidual (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
    w 3 s x*((p 3 x:ℂ)*extF K c Y x-2*s*extLightMomentum K c s Y x)

lemma ext_firstResidualD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extFirstResidual K c s Y) (w 3 s x*extG K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have V:=ext_VD K0 rt X'
  have J:=ext_light_momentumD K0 rt S A X
  have P:=(pD 3 x).ofReal_comp
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  apply (W.fun_mul ((P.fun_mul (V.fun_mul Q)).fun_sub (J.const_mul (2*s)))).congr_deriv
  unfold extG extF extLightSlope
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

lemma ext_F_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extF K c Y) (𝓝[>](0:ℝ)) (𝓝 (loadP 3 K c 0*H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon]
    exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L:ContinuousAt (loadP 3 K c) 0:=(ext_VD K0 rt (by norm_num)).continuousAt
  exact (L.tendsto.mono_left nhdsWithin_le_nhds).mul Y0

lemma ext_firstResidual_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extFirstResidual K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun x=>(p 3 x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have d:ContinuousAt (fun x=>(p 3 x:ℂ)) 0:=(pD 3 0).ofReal_comp.continuousAt
    simpa [p,f] using d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have F:=ext_F_tip K0 rt A
  have J:=ext_light_momentum_tip K0 rt S A
  unfold extFirstResidual
  apply ext_weight_mul_zero S
  simpa only [zero_mul,mul_zero,sub_zero] using (P.mul F).sub (J.const_mul (2*s))


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
