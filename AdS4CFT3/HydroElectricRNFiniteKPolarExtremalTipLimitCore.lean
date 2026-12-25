import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipSlope
/-!
# Second nonzero-frequency horizon integration by parts

The second weighted residual w[pG−2s(pF−2sJ)] has derivative
w(pG)' = w(p'G+pG'). The first sharpened bound on Y' controls
G'; p'G+pG' is O(x²). A second weighted primitive estimate
gives F−2sY'=O(x). Hence the true compact EF derivative tends
to V(0)H/(2s), including on the real-frequency axis.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extPD (x:ℝ):ℂ:=-(fp 3 (1-x):ℂ)
def extPDD (x:ℝ):ℂ:= -24*(1-(x:ℂ))+36*(1-(x:ℂ))^2
lemma ext_pDD (x:ℝ):HasDerivAt extPD (extPDD x) x:=by
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have e:HasDerivAt (fun u:ℝ=>-12*u^2+12*u^3) (-24*(1-x)+36*(1-x)^2) (1-x):=by
    apply ((((hasDerivAt_id' (1-x)).fun_pow 2).const_mul (-12)).fun_add
      (((hasDerivAt_id' (1-x)).fun_pow 3).const_mul 12)).congr_deriv
    ring
  convert ((e.comp x r).ofReal_comp).neg using 1
  · unfold extPD fp;funext y; simp only [Function.comp_apply,Pi.neg_apply];push_cast;ring
  · unfold extPDD;push_cast;ring

def extGD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPDD x*extF K c Y x
  +2*extPD x*extVD K c x*Y x+extPD x*loadP 3 K c x*extLightSlope K c s Y x
  +(p 3 x:ℂ)*extVDD K c x*Y x+2*extVD K c x*extLightMomentum K c s Y x
  +loadP 3 K c x*(extF K c Y x-2*s*extLightSlope K c s Y x)

lemma ext_GD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extG K c s Y) (extGD K c s Y x) x:=by
  have X':x∈Icc 0 1:=⟨X.1.le,X.2.le⟩
  have Q:=ext_light_fieldD K0 rt S s0 A X
  have V:=ext_VD K0 rt X'
  have VD:=ext_VDD K0 rt X'
  have J:=ext_light_momentumD K0 rt S A X
  have P:=(pD 3 x).ofReal_comp
  have PD:=ext_pDD x
  apply (((PD.fun_mul (V.fun_mul Q)).fun_add
    ((P.fun_mul VD).fun_mul Q)).fun_add (V.fun_mul J)).congr_deriv
  unfold extGD extPD extF extLightSlope
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

def extSecondResidual (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*((p 3 x:ℂ)*extG K c s Y x) - 2*s*extFirstResidual K c s Y x
def extSecondSource (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*extG K c s Y x+(p 3 x:ℂ)*extGD K c s Y x

lemma ext_secondResidualD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extSecondResidual K c s Y) (w 3 s x*extSecondSource K c s Y x) x:=by
  have P:=(pD 3 x).ofReal_comp
  have G:=ext_GD K0 rt S s0 A X
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  apply ((W.fun_mul (P.fun_mul G)).fun_sub
    ((ext_firstResidualD K0 rt S s0 A X).const_mul (2*s))).congr_deriv
  unfold extSecondSource extPD
  push_cast
  field_simp [ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)] <;>ring

lemma ext_G_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extG K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,G⟩:=ext_G_bound K0 rt S A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) (fun x X=>G x X)
  · have Q:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using Q.const_mul C

lemma ext_secondResidual_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extSecondResidual K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun x=>(p 3 x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have d:ContinuousAt (fun x=>(p 3 x:ℂ)) 0:=(pD 3 0).ofReal_comp.continuousAt
    simpa [p,f] using d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have G:=ext_G_tip K0 rt S A
  have W:=ext_weight_mul_zero S (show Tendsto (fun x=>(p 3 x:ℂ)*extG K c s Y x) _ _
    by simpa only [mul_zero] using P.mul G)
  have J:=ext_firstResidual_tip K0 rt S A
  unfold extSecondResidual
  simpa only [mul_zero,sub_zero] using W.sub (J.const_mul (2*s))


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
