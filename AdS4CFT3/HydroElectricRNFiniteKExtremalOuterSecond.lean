import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterReality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Independent static extremal RN outer solution

The nonzero real regular outer branch generates the second
physical solution by exact reduction of order on the actual
AdS₄ interval:
  B(u)=Y(u) ∫₀ᵘ dv/[f(v)Y(v)²].
The UV source of B vanishes, the actual UV canonical momentum
is reciprocal to Y(0), and the physical Wronskian is exactly 1.
This calculates both independent exterior solutions rather than
assuming an arbitrary connection matrix.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

def inverseWeight {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=
  1/((f 3 u:ℂ)*(uY (c:=c) h u)^2)
def secondIntegral {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=∫v in 0..u,inverseWeight (c:=c) h v
def secondY {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=uY (c:=c) h u*secondIntegral (c:=c) h u
def secondD {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=
  uD (c:=c) h u*secondIntegral (c:=c) h u+uY (c:=c) h u*inverseWeight (c:=c) h u
def secondP {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:=
  uP (c:=c) h u*secondIntegral (c:=c) h u+1/uY (c:=c) h u

lemma all_source_ne {K c l u:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ico 0 1):
    uY (c:=c) h.le u≠0:=by
  rcases U.1.eq_or_lt with z|z
  · subst u;exact outer_source_nonzero h K0 rt mass
  · exact no_node h K0 rt mass ⟨z,U.2⟩

lemma weightC {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    ContinuousOn (inverseWeight (c:=c) h.le) (Ico 0 1):=by
  intro u U
  have FC:ContinuousWithinAt (fun u:ℝ=>(f 3 u:ℂ)) (Ico 0 1) u:=(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have YC:ContinuousWithinAt (uY (c:=c) h.le) (Ico 0 1) u:=((uY_continuous (c:=c) h.le) u ⟨U.1,U.2.le⟩).mono Ico_subset_Icc_self
  have z:((f 3 u:ℂ)*(uY (c:=c) h.le u)^2)≠0:=mul_ne_zero (ofReal_ne_zero.mpr (extreme_f_pos U).ne') (pow_ne_zero 2 (all_source_ne h K0 rt mass U))
  have N:ContinuousWithinAt (fun _:ℝ=>(1:ℂ)) (Ico 0 1) u:=continuousWithinAt_const
  have M:ContinuousWithinAt (fun v:ℝ=>(f 3 v:ℂ)*(uY (c:=c) h.le v)^2) (Ico 0 1) u:=FC.mul (YC.pow 2)
  change ContinuousWithinAt (fun v:ℝ=>(1:ℂ)/((f 3 v:ℂ)*(uY (c:=c) h.le v)^2)) (Ico 0 1) u
  exact N.div M z

lemma inverse_continuousAt {K c l u:ℝ} (h:0<l) (K0:0<K)
    (rt:rootEq 3 K c) (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ioo 0 1):
    ContinuousAt (inverseWeight (c:=c) h.le) u:=by
  have C:=weightC h K0 rt mass
  exact (C u ⟨U.1.le,U.2⟩).continuousAt (Ico_mem_nhds U.1 U.2)

lemma second_integral_jet {K c l u:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ioo 0 1):
    HasDerivAt (secondIntegral (c:=c) h.le) (inverseWeight (c:=c) h.le u) u:=by
  have C:=weightC h K0 rt mass
  have IC:IntervalIntegrable (inverseWeight (c:=c) h.le) volume 0 u:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le U.1.le]
    exact C.mono (fun x X=>⟨X.1,X.2.trans_lt U.2⟩)
  have Q:=inverse_continuousAt h K0 rt mass U
  exact intervalIntegral.integral_hasDerivAt_right IC
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (C.mono Ioo_subset_Ico_self) u U)
    Q

theorem second_actual_wave {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    Wave 3 K c 0 (secondY (c:=c) h.le) (secondD (c:=c) h.le) (secondP (c:=c) h.le):=by
  have A:=actual_outer_wave h.le mass
  constructor
  · intro u U
    exact (A.field u U).fun_mul (second_integral_jet h K0 rt mass U)
  · intro u U
    unfold secondP secondD inverseWeight
    rw [A.momentum u U]
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (extreme_f_pos ⟨U.1.le,U.2⟩).ne'
    have y0:=all_source_ne h K0 rt mass ⟨U.1.le,U.2⟩
    field_simp [f0,y0] <;>ring
  · intro u U
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (extreme_f_pos ⟨U.1.le,U.2⟩).ne'
    have y0:=all_source_ne h K0 rt mass ⟨U.1.le,U.2⟩
    apply (((A.equation u U).fun_mul (second_integral_jet h K0 rt mass U)).fun_add
      ((hasDerivAt_const u (1:ℂ)).fun_div (A.field u U) y0)).congr_deriv
    unfold secondY inverseWeight
    rw [A.momentum u U]
    simp only [zero_pow (by norm_num:2≠0),zero_mul,zero_add]
    field_simp [f0,y0] <;>ring

theorem exact_outer_wronskian {K c l u:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ico 0 1):
    uY (c:=c) h.le u*secondP (c:=c) h.le u-uP (c:=c) h.le u*secondY (c:=c) h.le u=1:=by
  unfold secondP secondY
  field_simp [all_source_ne h K0 rt mass U] <;>ring

theorem second_uv {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    secondY (c:=c) h.le 0=0 ∧ secondP (c:=c) h.le 0=1/uY (c:=c) h.le 0:=by
  simp [secondY,secondP,secondIntegral]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
