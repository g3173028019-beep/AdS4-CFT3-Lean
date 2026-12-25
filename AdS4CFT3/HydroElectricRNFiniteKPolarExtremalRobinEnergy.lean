import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalWaveEnds
import AdS4CFT3.HydroElectricRNFiniteKPolarRobinRigidity
/-!
# Exact no-pole energy and Wronskian argument at extremality

The same strictly positive polar shifted energy applies in
the full extremal exterior, as positivity requires f>0 there
rather than a linear horizon lower bound. Both endpoint fluxes
are supplied by the actual new single-integral wave. Thus
the horizon-normalized complex optical field has nonzero true
Robin source for every s≠0 in the closed causal half-plane.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_density_pos {K c u:ℝ} {s Y D:ℂ} (K0:0<K)
    (rt:rootEq 3 K c) (U:u∈Ioo 0 1) (yn:Y≠0):
    0<Polar.density 3 K c u s Y D:=by
  have V:=deformation_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  have Y0:0<normSq Y:=lt_of_le_of_ne (normSq_nonneg _) (fun H=>yn (normSq_eq_zero.mp H.symm))
  unfold Polar.density
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.le (normSq_nonneg _))
    (mul_pos (add_pos_of_pos_of_nonneg V (div_nonneg (normSq_nonneg _) F.le)) Y0)

lemma ext_density_nn {K c u:ℝ} {s Y D:ℂ} (K0:0<K)
    (rt:rootEq 3 K c) (U:u∈Ioo 0 1):
    0≤Polar.density 3 K c u s Y D:=by
  have V:=deformation_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  unfold Polar.density
  exact add_nonneg (mul_nonneg F.le (normSq_nonneg _))
    (mul_nonneg (add_nonneg V.le (div_nonneg (normSq_nonneg _) F.le)) (normSq_nonneg _))

lemma ext_energyD {K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c s Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (Polar.flux 3 K c s Y P) (s.re*Polar.density 3 K c u s (Y u) (D u)) u:=by
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  have cd:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have C:denom K c u≠0:=(cd.1.trans_le cd.2).ne'
  have yd:=A.field u U
  have d:=(A.equation u U).fun_add ((SD (a:=3) C).ofReal_comp.fun_mul yd)
  apply (dotD (yd.const_mul s) d).congr_deriv
  rw [A.momentum u U,←polar_energy_algebra F.ne' C s (Y u) (D u)]
  congr 1
  ring

lemma ext_flux_monotone {K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c s Y D P)
    (S:0≤s.re):MonotoneOn (Polar.flux 3 K c s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (ext_energyD K0 rt A U).continuousAt.continuousWithinAt
  · intro u U;exact (ext_energyD K0 rt A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(ext_energyD K0 rt A U).deriv]
    exact mul_nonneg S (ext_density_nn K0 rt U)

theorem ext_no_growing {K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c s Y D P)
    (S:0<s.re)
    (UV:Tendsto (Polar.flux 3 K c s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (Polar.flux 3 K c s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have f:=zero_from_endpoints (ext_flux_monotone K0 rt A S.le) UV IR
  intro u U
  have z:HasDerivAt (Polar.flux 3 K c s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact f v V
  by_contra e
  have pp:=mul_pos S (ext_density_pos (s:=s) (D:=D u) K0 rt U e)
  exact pp.ne' ((ext_energyD K0 rt A U).unique z)

theorem ext_robin_nonzero {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (h0:H≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    extRobin K c s Y≠0:=by
  intro src
  have W:=ext_actual_wave K0 rt S s0 A
  have B:=ext_boundary_shift K0 rt S A
  rw [src] at B
  have F:=ext_boundary_field A
  rcases S.lt_or_eq with growing|axis
  · have UV:Tendsto (Polar.flux 3 K c s (extSchY s Y) (extSchP K c s Y))
        (𝓝[>](0:ℝ)) (𝓝 0):=by
      change Tendsto (fun u=>dot (s*extSchY s Y u) (Polar.shiftMomentum 3 K c u
        (extSchY s Y u) (extSchP K c s Y u))) _ _
      simpa [dot] using dot_limit (F.const_mul s) B
    have z:=ext_no_growing K0 rt W growing UV (ext_growing_tip K0 rt growing A)
    have h:Tendsto (fun u=>Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
      have Z:=z u U
      unfold extSchY at Z
      exact ((mul_eq_zero.mp Z).resolve_left (Complex.exp_ne_zero _)).symm
    exact h0 (tendsto_nhds_unique (ext_ir_Y A) h)
  · have UV:Tendsto (fun u=>cross (extSchY s Y u) (extSchP K c s Y u))
        (𝓝[>](0:ℝ)) (𝓝 0):=by
      have T:=cross_limit F B
      simp only [cross,Complex.zero_re,Complex.zero_im,mul_zero,sub_zero] at T
      exact T.congr' (Eventually.of_forall (fun u=>by
        change cross (extSchY s Y u) _=cross (extSchY s Y u) _
        exact Polar.cross_shift 3 K c u _ _))
    exact h0 (Polar.real_axis_amplitude axis.symm s0 W UV (ext_real_axis_tip K0 rt axis.symm A))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
