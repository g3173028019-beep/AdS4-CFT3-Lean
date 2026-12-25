import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSingleFixedPoint
import AdS4CFT3.HydroElectricRNFiniteKPolarPhysicalEnds
/-!
# True extremal RN wave and its horizon amplitude

Differentiating the newly constructed single-integral
nonzero-frequency field recovers the exact EF radial ODE.
The true Schwarzschild mode has the actual optical phase,
canonical momentum and all ordinary radial derivatives on the
full open exterior. At the extremal horizon the compact
EF amplitude is fixed and pY′ vanishes; no fictitious linear
lapse bound is used.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def extLightMomentum (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  inner 0 1 (w 3 s) (loadP 3 K c) Y x/w 3 s x
def extLightSlope (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  extLightMomentum K c s Y x/(p 3 x:ℂ)

lemma ext_p_nonzero {x:ℝ} (X:x∈Ioc 0 1):(p 3 x:ℂ)≠0:=
  ofReal_ne_zero.mpr (ext_f_pos (reverse_chart X)).ne'

lemma ext_light_momentumD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extLightMomentum K c s Y)
      (loadP 3 K c x*Y x-2*s*extLightSlope K c s Y x) x:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have X':x∈Ioc 0 1:=⟨X.1,X.2.le⟩
  have w0:=w_nonzero 3 s x
  have p0:=ext_p_nonzero X'
  apply ((P.inner_jet A.continuous X).fun_div (ext_weightD X' s) w0).congr_deriv
  unfold extLightSlope extLightMomentum
  push_cast
  field_simp [w0,p0] <;>ring

lemma ext_light_fieldD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt Y (extLightSlope K c s Y x) x:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have J1:HasDerivAt (inner 0 1 (fun _=>1) (loadP 3 K c) Y)
      (loadP 3 K c x*Y x) x:=by
    simpa only [one_mul] using (onePatch P).inner_jet A.continuous X
  have D:=((J1.fun_sub (ext_light_momentumD K0 rt S A X)).div_const (2*s)).const_add H
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [s0] <;>ring
  · filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    exact A.equation v ⟨V.1.le,V.2.le⟩

lemma ext_light_slopeD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (extLightSlope K c s Y)
      ((loadP 3 K c x*Y x+((fp 3 (1-x):ℂ)-2*s)*extLightSlope K c s Y x)/(p 3 x:ℂ)) x:=by
  have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((ext_light_momentumD K0 rt S A X).fun_div ((pD 3 x).ofReal_comp) p0).congr_deriv
  unfold extLightSlope
  push_cast
  field_simp [p0]
  ring

lemma ext_light_momentum_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extLightMomentum K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  obtain ⟨B,B0,h⟩:=slab_bdd (R:=0) (b:=1) A.continuous.continuousOn
  apply squeeze_zero_norm' (a:=fun x:ℝ=>M*B*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact inner_small P ⟨X.1,X.2.le⟩ (fun y Y=>h y ⟨Y.1,Y.2.trans X.2.le⟩)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul (M*B)

def extSchY (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=phase 3 s u*Y (1-u)
def extSchD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  phase 3 s u*(-extLightSlope K c s Y (1-u)-s/(f 3 u:ℂ)*Y (1-u))
def extSchP (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  phase 3 s u*(-extLightMomentum K c s Y (1-u)-s*Y (1-u))

lemma ext_reverse_radial (u:ℝ):p 3 (1-u)=f 3 u:=by
  unfold p
  rw [show 1-(1-u)=u by ring]

lemma ext_reverse_load (K c u:ℝ):loadP 3 K c (1-u)=(potential 3 K c u:ℂ):=by
  unfold loadP
  rw [show 1-(1-u)=u by ring]

theorem ext_actual_wave {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Polar.Wave 3 K c s (extSchY s Y) (extSchD K c s Y) (extSchP K c s Y):=by
  constructor
  · intro u U
    have X:1-u∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr U.2,sub_lt_self _ U.1⟩
    have r:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=
      ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have D:=((ext_light_fieldD K0 rt S s0 A X).scomp u r)
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul D).congr_deriv
    unfold extSchD
    simp only [Complex.real_smul,Function.comp_apply,Pi.neg_apply]
    push_cast
    ring
  · intro u U
    have p0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    unfold extSchP extSchD extLightSlope
    rw [ext_reverse_radial]
    field_simp [p0] <;>ring
  · intro u U
    have X:1-u∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr U.2,sub_lt_self _ U.1⟩
    have r:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=
      ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have D:=((ext_light_momentumD K0 rt S A X).scomp u r).neg.fun_sub
      (((ext_light_fieldD K0 rt S s0 A X).scomp u r).const_mul s)
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul D).congr_deriv
    unfold extSchY extLightSlope
    simp only [Complex.real_smul,Function.comp_apply,Pi.neg_apply]
    rw [ext_reverse_load,ext_reverse_radial]
    push_cast
    field_simp [ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
