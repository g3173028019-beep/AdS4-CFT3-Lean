import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSingle
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalActualWave
/-!
# Actual extremal axial light derivatives and physical wave

The axial polynomial-potential single-fixed-point field is
differentiated in the true compact chart. Unlike the polar
rational equation this master is regular as a potential at
K=0, but the double-zero blackening still requires the
nonzero-frequency single-integral Volterra construction.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def axialJ (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  Jost.inner 0 1 (w 3 s) (load 3 K c) Y x/w 3 s x
def axialQ (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  axialJ K c s Y x/(p 3 x:ℂ)

lemma axial_JD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialJ K c s Y) (load 3 K c x*Y x-2*s*axialQ K c s Y x) x:=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have X':x∈Ioc 0 1:=⟨X.1,X.2.le⟩
  have w0:=w_nonzero 3 s x
  have p0:=ext_p_nonzero X'
  apply ((P.inner_jet A.continuous X).fun_div (ext_weightD X' s) w0).congr_deriv
  unfold axialQ axialJ
  push_cast
  field_simp [w0,p0] <;>ring

lemma axial_YD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):HasDerivAt Y (axialQ K c s Y x) x:=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have J1:HasDerivAt (Jost.inner 0 1 (fun _=>1) (load 3 K c) Y)
    (load 3 K c x*Y x) x:=by
    simpa only [one_mul] using (onePatch P).inner_jet A.continuous X
  have D:=((J1.fun_sub (axial_JD S A X)).div_const (2*s)).const_add H
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [s0] <;>ring
  · filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    exact A.equation v ⟨V.1.le,V.2.le⟩

lemma axial_QD {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialQ K c s Y)
      ((load 3 K c x*Y x+((fp 3 (1-x):ℂ)-2*s)*axialQ K c s Y x)/(p 3 x:ℂ)) x:=by
  have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((axial_JD S A X).fun_div ((pD 3 x).ofReal_comp) p0).congr_deriv
  unfold axialQ
  push_cast
  field_simp [p0]
  ring

lemma axial_J_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialJ K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  obtain ⟨B,B0,h⟩:=slab_bdd (R:=0) (b:=1) A.continuous.continuousOn
  apply squeeze_zero_norm' (a:=fun x:ℝ=>M*B*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact inner_small P ⟨X.1,X.2.le⟩ (fun y Y=>h y ⟨Y.1,Y.2.trans X.2.le⟩)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul (M*B)

def axialSchD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  phase 3 s u*(-axialQ K c s Y (1-u)-s/(f 3 u:ℂ)*Y (1-u))
def axialSchP (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  phase 3 s u*(-axialJ K c s Y (1-u)-s*Y (1-u))

lemma axial_reverse_load (K c u:ℝ):load 3 K c (1-u)=(V 3 K c u:ℂ):=by
  unfold load
  rw [show 1-(1-u)=u by ring]

theorem axial_actual_wave {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    FiniteKStability.Wave 3 K c s (extSchY s Y) (axialSchD K c s Y) (axialSchP K c s Y):=by
  constructor
  · intro u U
    have X:1-u∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr U.2,sub_lt_self _ U.1⟩
    have r:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=
      ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have D:=((axial_YD S s0 A X).scomp u r)
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul D).congr_deriv
    unfold axialSchD
    simp only [Complex.real_smul,Function.comp_apply]
    push_cast;ring
  · intro u U
    have p0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
    unfold axialSchP axialSchD axialQ
    rw [ext_reverse_radial]
    field_simp [p0] <;>ring
  · intro u U
    have X:1-u∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr U.2,sub_lt_self _ U.1⟩
    have r:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=
      ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have D:=((axial_JD S A X).scomp u r).neg.fun_sub (((axial_YD S s0 A X).scomp u r).const_mul s)
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul D).congr_deriv
    unfold extSchY axialQ
    simp only [Complex.real_smul,Function.comp_apply,Pi.neg_apply]
    rw [axial_reverse_load,ext_reverse_radial]
    push_cast
    field_simp [ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'] <;>ring

/-- Simultaneous actual axial wave existence on the full
extremal exterior with arbitrary horizon amplitude at s≠0. -/
theorem axial_extremal_global_wave (K c:ℝ) {s:ℂ} (S:0≤s.re) (s0:s≠0) (H:ℂ):
    ∃Y,SingleSolves s (w 3 s) (load 3 K c) H Y∧
      FiniteKStability.Wave 3 K c s (extSchY s Y) (axialSchD K c s Y) (axialSchP K c s Y):=by
  obtain ⟨Y,A,_,_⟩:=actual_axial_extremal_incoming K c S s0 H
  exact ⟨Y,A,axial_actual_wave S s0 A⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
