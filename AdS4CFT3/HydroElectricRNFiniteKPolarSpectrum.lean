import AdS4CFT3.HydroElectricRNFiniteKPolarGlobalRobin
/-!
# Actual polar spectral absorption in the Robin ensemble

The response conjugate to the unit Robin source is minus the
ordinary boundary value. The conserved real-axis Wronskian
of the actual incoming mode equals ω times the squared
horizon amplitude. Since the horizon amplitude is nonzero,
the spectral weight is strictly positive at every nonzero
real frequency. This is a polar master result, not yet the
full longitudinal energy-density laboratory correlator.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

lemma cross_limits_eq {Y P:ℝ→ℂ} {L R:ℝ}
    (C:∀u v:ℝ,u∈Ioo 0 1→v∈Ioo 0 1→cross (Y u) (P u)=cross (Y v) (P v))
    (UV:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[>](0:ℝ)) (𝓝 L))
    (IR:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[<](1:ℝ)) (𝓝 R)):L=R:=by
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have Left:Tendsto (fun _:ℝ=>cross (Y (1/2)) (P (1/2))) (𝓝[>](0:ℝ)) (𝓝 L):=by
    apply UV.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact C u (1/2) U m
  have Right:Tendsto (fun _:ℝ=>cross (Y (1/2)) (P (1/2))) (𝓝[<](1:ℝ)) (𝓝 R):=by
    apply IR.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact C u (1/2) U m
  exact (tendsto_nhds_unique Left tendsto_const_nhds).trans (tendsto_nhds_unique tendsto_const_nhds Right)

theorem physical_crossing {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (axis:s.re=0) (A:Regular a K c s Y D):
    cross (Y 0) (robin K c s Y D)= -s.im*normSq (Y 1):=by
  have B:=boundary_shift_limit ha hot K0 rt A
  have F:=boundary_field_limit ha hot A
  have UV:Tendsto (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u))
    (𝓝[>](0:ℝ)) (𝓝 (cross (Y 0) (robin K c s Y D))) :=by
    apply (cross_limit F B).congr'
    filter_upwards with u
    exact cross_shift a K c u _ _
  have W:=physical_wave ha hot A
  exact cross_limits_eq (fun u v U V=>cross_const axis W U V) UV (real_axis_tip axis A)

theorem named_axis_weight {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (axis:s.re=0):
    (response ha hot K0 rt (s:=s) (by rw [axis])).im=
      -s.im*normSq (unitY ha hot K0 rt (s:=s) (by rw [axis]) 1):=by
  have U:=unit_spec ha hot K0 rt (s:=s) (show 0≤s.re by rw [axis])
  have e:=physical_crossing ha hot K0 rt axis U.1
  rw [U.2.1] at e
  simpa [response,cross] using e

theorem positive_absorption {a K c ω:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (ω0:ω≠0):
    0<(response ha hot K0 rt (s:=-I*(ω:ℂ)) (by simp [Complex.mul_re])).im/ω:=by
  have axis:(-I*(ω:ℂ)).re=0:=by simp [Complex.mul_re]
  have e:=named_axis_weight ha hot K0 rt axis
  have j:(-I*(ω:ℂ)).im= -ω:=by simp [Complex.mul_im]
  rw [j,neg_neg] at e
  rw [e,mul_div_cancel_left₀ _ ω0]
  have U:=unit_spec ha hot K0 rt (s:=-I*(ω:ℂ)) (show 0≤(-I*(ω:ℂ)).re by rw [axis])
  exact lt_of_le_of_ne (normSq_nonneg _) (fun h=>U.2.2 (normSq_eq_zero.mp h.symm))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
