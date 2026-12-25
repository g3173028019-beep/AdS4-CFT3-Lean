import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipLimit
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalGlobalRobin
import AdS4CFT3.HydroElectricRNFiniteKPolarRegular
/-!
# Extremal physical Regular master and actual causal source

The compact horizon slope obtained by two genuine weighted
oscillatory estimates is the exact indicial derivative.
Filling only the endpoint, then reversing the light chart,
gives a true strongly regular polar EF master in the original
RN inverse-radius coordinate. The nonzero Robin source is the
actual ordinary UV derivative plus c/K times the boundary field
minus s times that field.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extFilledSlope (K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then loadP 3 K c 0*H/(2*s) else extLightSlope K c s Y x
def extReverseSlope (K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -extFilledSlope K c s H Y (1-u)

lemma ext_fill_continuous {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ContinuousOn (extFilledSlope K c s H Y) (Icc 0 1):=by
  obtain ⟨M,G⟩:=ext_weight_patch K0 rt S
  have W:ContinuousOn (extLightMomentum K c s Y) (Ioc 0 1):=
    (G.inner_continuous A.continuous).continuousOn.div G.phase G.nonzero
  have P:ContinuousOn (fun x=>(p 3 x:ℂ)) (Ioc 0 1):=
    fun x _=>(pD 3 x).ofReal_comp.continuousAt.continuousWithinAt
  have C:ContinuousOn (extLightSlope K c s Y) (Ioc 0 1):=
    W.div P fun x X=>ext_p_nonzero X
  intro x X
  rcases X.1.eq_or_lt with eq|xp
  · subst x
    have T:=ext_slope_limit K0 rt S s0 A
    have Q:ContinuousWithinAt (extFilledSlope K c s H Y) (Ici 0) 0:=by
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto (extFilledSlope K c s H Y) (𝓝[>](0:ℝ)) (𝓝 (extFilledSlope K c s H Y 0))
      rw [extFilledSlope,if_pos rfl]
      apply T.congr'
      filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
      exact (if_neg X.ne').symm
    exact Q.mono Icc_subset_Ici_self
  · have N:Ioc (0:ℝ) 1∈𝓝[Icc 0 1]x:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds xp),self_mem_nhdsWithin] with v (V:0<v) (W:v∈Icc (0:ℝ) 1)
      exact ⟨V,W.2⟩
    have e:extFilledSlope K c s H Y=ᶠ[𝓝[Icc 0 1] x]extLightSlope K c s Y:=by
      filter_upwards [N] with v V
      exact if_neg V.1.ne'
    exact (C x ⟨xp,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq e (if_neg xp.ne')

theorem ext_actual_regular {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Polar.Regular 3 K c s (reverseField Y) (extReverseSlope K c s H Y):=by
  constructor
  · exact (A.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  · exact ((ext_fill_continuous K0 rt S s0 A).comp (continuous_const.sub continuous_id).continuousOn
      FiniteKStability.reverse_maps).neg
  · intro u U
    let x:=1-u
    have X:=reverse_chart_open U
    have RX:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have B:=ext_light_fieldD K0 rt S s0 A X
    have C:=ext_light_slopeD K0 rt S A X
    have E:extReverseSlope K c s H Y=ᶠ[𝓝 u] fun v=>-extLightSlope K c s Y (1-v):=by
      filter_upwards [Iio_mem_nhds U.2] with v V
      unfold extReverseSlope extFilledSlope;rw [if_neg (sub_ne_zero.mpr V.ne')]
    let Z:ℂ:=(loadP 3 K c x*Y x+((fp 3 (1-x):ℂ)-2*s)*extLightSlope K c s Y x)/(p 3 x:ℂ)
    refine ⟨Z,?_,?_,?_⟩
    · apply (B.scomp u RX).congr_deriv
      unfold extReverseSlope extFilledSlope;rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      simp [Complex.real_smul]
    · apply (((C.scomp u RX).neg).congr_of_eventuallyEq E).congr_deriv
      simp [Z,x]
    · have d:p 3 x=f 3 u:=ext_reverse_radial u
      have k:1-x=u:=by dsimp [x];ring
      have p0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
      unfold Z loadP;rw [d,k]
      unfold extReverseSlope extFilledSlope reverseField
      rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      dsimp [x];field_simp [p0] <;>ring

lemma ext_actual_Robin {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}:
    extRobin K c s Y=
      extReverseSlope K c s H Y 0+((c/K:ℝ)-s)*reverseField Y 0:=by
  unfold extRobin extReverseSlope extFilledSlope reverseField extLightSlope
  norm_num [p,f]

lemma ext_actual_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    reverseField Y 1=H∧extReverseSlope K c s H Y 1=-(loadP 3 K c 0*H/(2*s)):=by
  simp [reverseField,extReverseSlope,extFilledSlope,A.horizon]

theorem ext_actual_global_regular {K c:ℝ} {s:ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃H:ℂ,∃Y D:ℝ→ℂ,Polar.Regular 3 K c s Y D ∧
      D 0+((c/K:ℝ)-s)*Y 0=R ∧
      Y 1=H∧D 1=-(loadP 3 K c 0*H/(2*s)):=by
  obtain ⟨H,Y,A,src,_,_⟩:=actual_extremal_robin K0 rt S s0 R
  refine ⟨H,reverseField Y,extReverseSlope K c s H Y,ext_actual_regular K0 rt S s0 A,?_,ext_actual_tip A⟩
  rwa [←ext_actual_Robin]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
