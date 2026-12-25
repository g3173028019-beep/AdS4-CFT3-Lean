import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialActualWave
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-!
# True axial extremal UV value, slope and canonical momentum

The extremal horizon is singular but the ordinary AdS endpoint
x=1 is not. The actual weighted numerator is continuous there,
p(1)=w(1)=1. Its true compact ordinary derivative and the
physical Schwarzschild canonical momentum have finite explicit
UV limits. This avoids imposing an independent boundary
derivative datum on the actual extremal field.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma axial_J_continuous {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ContinuousOn (axialJ K c s Y) (Ioc 0 1):=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  exact (P.inner_continuous A.continuous).continuousOn.div P.phase P.nonzero

lemma uv_reverse:Tendsto (fun u:ℝ=>1-u) (𝓝[>](0:ℝ)) (𝓝[<](1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h:Tendsto (fun u:ℝ=>u) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using h.const_sub (1:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with x X
    exact sub_lt_self _ (show 0<x from X)

lemma axial_J_uv {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>axialJ K c s Y (1-u)) (𝓝[>](0:ℝ)) (𝓝 (axialJ K c s Y 1)):=by
  have G:=axial_J_continuous S A
  have T:Tendsto (axialJ K c s Y) (𝓝[<](1:ℝ)) (𝓝 (axialJ K c s Y 1)):=
    (G 1 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ioc_self)))
  exact T.comp uv_reverse

lemma axial_Q_uv {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>axialQ K c s Y (1-u)) (𝓝[>](0:ℝ)) (𝓝 (axialJ K c s Y 1)):=by
  have T:=axial_J_uv S A
  have F:Tendsto (fun u=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    have B:ContinuousAt (fun u=>(f 3 u:ℂ)) 0:=(fp_is_deriv 3 0).ofReal_comp.continuousAt
    simpa [f] using B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have P:=T.div F one_ne_zero
  unfold axialQ
  simp_rw [ext_reverse_radial]
  have Q:Tendsto ((fun u=>axialJ K c s Y (1-u))/(fun u=>(f 3 u:ℂ)))
      (𝓝[>](0:ℝ)) (𝓝 (axialJ K c s Y 1)):=by simpa only [div_one] using P
  convert Q using 1

lemma axial_Y_uv {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>Y (1-u)) (𝓝[>](0:ℝ)) (𝓝 (Y 1)):=by
  have T:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=
    A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact T.comp uv_reverse

theorem axial_actual_boundary_derivative {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    HasDerivWithinAt (fun u=>Y (1-u)) (-(axialJ K c s Y 1)) (Ici 0) 0:=by
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>Y (1-u)) (-(axialQ K c s Y (1-u))) u:=by
    intro u U
    have X:1-u∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr U.2,sub_lt_self _ U.1⟩
    have r:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=
      ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    apply ((axial_YD S s0 A X).scomp u r).congr_deriv
    simp [Complex.real_smul]
  have C:Continuous (fun u=>Y (1-u)):=A.continuous.comp (continuous_const.sub continuous_id)
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(D x X).differentiableAt.differentiableWithinAt)
    C.continuousAt.continuousWithinAt (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
  apply (axial_Q_uv S A).neg.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact (D x X).deriv.symm

theorem axial_actual_uv_values {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (extSchY s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 1))∧
      Tendsto (axialSchP K c s Y) (𝓝[>](0:ℝ))
        (𝓝 (-axialJ K c s Y 1-s*Y 1)):=by
  have Y0:=axial_Y_uv A
  have J:=axial_J_uv S A
  refine ⟨?_,?_⟩
  · change Tendsto (fun u=>phase 3 s u*Y (1-u)) _ _
    simpa only [one_mul] using (ext_phase_boundary s).mul Y0
  · change Tendsto (fun u=>phase 3 s u*(-axialJ K c s Y (1-u)-s*Y (1-u))) _ _
    simpa only [one_mul] using (ext_phase_boundary s).mul (J.neg.sub (Y0.const_mul s))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
