import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialTipLimit
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialNoPole
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularFourth
/-!
# Actual strong extremal axial RegularEF master

The compact axial field's actual derivative has the exact
finite indicial limit at nonzero closed-causal frequency.
After reversing to inverse radius this gives the existing
strong RegularEF predicate on the complete closed exterior,
with true equation and both actual endpoint slopes.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialFilledSlope (K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then load 3 K c 0*H/(2*s) else axialQ K c s Y x
def axialReverseSlope (K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -axialFilledSlope K c s H Y (1-u)

lemma axial_fill_cont {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ContinuousOn (axialFilledSlope K c s H Y) (Icc 0 1):=by
  have J:=axial_J_continuous S A
  have P:ContinuousOn extP (Ioc 0 1):=fun x _=>(extPD_actual x).continuousAt.continuousWithinAt
  have Q:ContinuousOn (axialQ K c s Y) (Ioc 0 1):=J.div P (fun x X=>ext_p_nonzero X)
  apply endpoint_filled_cont (G:=axialQ K c s Y) (fun x X=>if_neg X.1.ne') _ Q
  simp only [if_pos rfl]
  apply (axial_horizon_slope_limit S s0 A).congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  exact (if_neg (show 0<x from X).ne').symm

theorem axial_actual_regular {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    RegularEF 3 K c s (reverseField Y) (axialReverseSlope K c s H Y):=by
  constructor
  · exact (A.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  · exact ((axial_fill_cont S s0 A).comp (continuous_const.sub continuous_id).continuousOn
      FiniteKStability.reverse_maps).neg
  · intro u U
    let x:=1-u
    have X:=reverse_chart_open U
    have RX:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=Polar.reverseD u
    have B:=axial_YD S s0 A X
    have C:=axial_QD S A X
    have E:axialReverseSlope K c s H Y=ᶠ[𝓝 u] fun v=>-axialQ K c s Y (1-v):=by
      filter_upwards [Iio_mem_nhds U.2] with v V
      unfold axialReverseSlope axialFilledSlope;rw [if_neg (sub_ne_zero.mpr V.ne')]
    let Z:ℂ:=(load 3 K c x*Y x+((fp 3 (1-x):ℂ)-2*s)*axialQ K c s Y x)/(p 3 x:ℂ)
    refine ⟨Z,?_,?_,?_⟩
    · apply (B.scomp u RX).congr_deriv
      unfold axialReverseSlope axialFilledSlope
      rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      simp [Complex.real_smul]
    · apply (((C.scomp u RX).neg).congr_of_eventuallyEq E).congr_deriv
      simp [Z,x]
    · have d:p 3 x=f 3 u:=ext_reverse_radial u
      have k:1-x=u:=by dsimp [x];ring
      have p0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
      unfold Z load;rw [d,k]
      unfold axialReverseSlope axialFilledSlope reverseField
      rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      dsimp [x];field_simp [p0] <;>ring

theorem axial_extremal_strong_dirichlet {K c:ℝ} {s:ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃H:ℂ,∃Y D:ℝ→ℂ,RegularEF 3 K c s Y D∧Y 0=R∧Y 1=H∧
      D 1=-(V 3 K c 1:ℂ)*H/(2*s):=by
  obtain ⟨H,Y,A,src,_,_⟩:=axial_extremal_dirichlet K0 rt S s0 R
  refine ⟨H,reverseField Y,axialReverseSlope K c s H Y,axial_actual_regular S s0 A,?_,?_,?_⟩
  · simpa [reverseField] using src
  · simpa [reverseField] using A.horizon
  · simp [axialReverseSlope,axialFilledSlope,load]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
