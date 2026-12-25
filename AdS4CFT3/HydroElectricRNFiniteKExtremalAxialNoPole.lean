import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialFluxEnds
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEnergy
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalGlobalRobin
/-!
# True nonzero-frequency axial extremal Dirichlet BVP

Positive-real Laplace frequency gives actual coercive deformed
energy. Purely imaginary nonzero frequency gives the true
Wronskian horizon amplitude. The actual UV source is therefore
nonzero for the unit horizon amplitude at both physical axial
roots, even at K=0. Scaling and true single-integral uniqueness
give arbitrary complex Dirichlet source and unique incoming
field on the whole compact extremal exterior.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

lemma axial_ext_actual_energyD {K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (A:Wave 3 K c s Y D P) (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (flux 3 s Y P) (s.re*density 3 K c u s (Y u) (D u)) u:=by
  have yd:=A.field u U
  have fd:HasDerivAt (fun v=>P v-(d 3 v:ℂ)*Y v)
    ((s^2*((f 3 u)⁻¹:ℝ)+(V 3 K c u:ℂ))*Y u-
      ((dd 3 u:ℂ)*Y u+(d 3 u:ℂ)*D u)) u:=
    (A.equation u U).fun_sub ((dD U.1.ne').ofReal_comp.fun_mul yd)
  apply (dotD (yd.const_mul s) fd).congr_deriv
  rw [A.momentum u U,←completed_square (ext_f_pos ⟨U.1.le,U.2⟩).ne' U.1.ne' s (Y u) (D u)]
  congr 1;ring

lemma axial_ext_flux_monotone {K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (A:Wave 3 K c s Y D P) (S:0≤s.re):
    MonotoneOn (flux 3 s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (axial_ext_actual_energyD A U).continuousAt.continuousWithinAt
  · intro u U;exact (axial_ext_actual_energyD A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(axial_ext_actual_energyD A U).deriv]
    exact mul_nonneg S (axial_ext_density_nonneg K0 rt U)

theorem axial_ext_no_growing {K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (A:Wave 3 K c s Y D P) (S:0<s.re)
    (UV:Tendsto (flux 3 s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (flux 3 s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (axial_ext_flux_monotone K0 rt A S.le) UV IR
  intro u U
  have z:HasDerivAt (flux 3 s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  have s0:s≠0:=by intro h;rw [h,Complex.zero_re] at S;exact S.false
  have pp:=mul_pos S (axial_ext_density_positive (D:=D u) K0 rt U s0 e)
  exact pp.ne' ((axial_ext_actual_energyD A U).unique z)

theorem axial_ext_src_nonzero {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (H0:H≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Y 1≠0:=by
  intro E
  have W:=axial_actual_wave S s0 A
  have B:=axial_uv_fluxes S s0 A E
  rcases S.lt_or_eq with growing|axis
  · have z:=axial_ext_no_growing K0 rt W growing B.1 (axial_ir_growing growing A)
    have h:Tendsto (fun u=>Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
      have Z:=z u U
      unfold extSchY at Z
      exact ((mul_eq_zero.mp Z).resolve_left (Complex.exp_ne_zero _)).symm
    exact H0 (tendsto_nhds_unique (axial_Y_ir A) h)
  · exact H0 (real_axis_amplitude axis.symm s0 W B.2 (axial_ir_axis axis.symm A))

theorem axial_extremal_dirichlet {K c:ℝ} {s:ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃H:ℂ,∃Y:ℝ→ℂ,
      SingleSolves s (w 3 s) (load 3 K c) H Y ∧Y 1=R∧
      Wave 3 K c s (extSchY s Y) (axialSchD K c s Y) (axialSchP K c s Y)∧
      ∀G:ℂ,∀Z:ℝ→ℂ,SingleSolves s (w 3 s) (load 3 K c) G Z→Z 1=R→EqOn Z Y (Icc 0 1):=by
  obtain ⟨Y,A,_,_⟩:=actual_axial_extremal_incoming K c S s0 1
  have n:=axial_ext_src_nonzero K0 rt S s0 one_ne_zero A
  let g:=R/Y 1
  let X:=fun x=>g*Y x
  have B:SingleSolves s (w 3 s) (load 3 K c) g X:=by
    simpa only [mul_one] using A.scale g
  have src:X 1=R:=by unfold X g;field_simp [n]
  refine ⟨g,X,B,src,axial_actual_wave S s0 B,?_⟩
  intro G Z C Csrc
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have D:=single_unique P s0 C (show SingleSolves s (w 3 s) (load 3 K c) G
    (fun x=>G*Y x) by simpa only [mul_one] using A.scale G)
  have e:Z 1=G*Y 1:=D (by norm_num)
  have g':G=g:=by rw [Csrc] at e;exact (eq_div_iff n).mpr e.symm
  intro x U
  simpa [X,g'] using D U

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
