import AdS4CFT3.HydroElectricRNFiniteKPolarAnalyticResponse
/-!
# Polar Robin admittance is positive-real in the retarded interior

The adapted energy has strictly positive derivative for any
nonzero field at Re s>0, and vanishing tip flux for incoming
solutions. With unit Robin source the actual boundary energy
is Re(sY(0)). The resulting admittance sG=−sY(0) therefore
has strictly positive real part throughout the open causal
half-plane, not only on the Fourier axis.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem positive_real_admittance {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (hs:0<s.re):
    0<(s*response ha hot K0 rt hs.le).re:=by
  obtain ⟨A,src,H⟩:=unit_spec ha hot K0 rt hs.le
  let Y:=unitY ha hot K0 rt hs.le
  let D:=unitD ha hot K0 rt hs.le
  let F:=flux a K c s (fieldSch a s Y) (momSch a s Y D)
  have W:=physical_wave ha hot A
  have mono:=flux_monotone ha hot K0 rt W hs.le
  have B:=boundary_shift_limit ha hot K0 rt A
  rw [src] at B
  have F0:=boundary_field_limit ha hot A
  have UV:Tendsto F (𝓝[>](0:ℝ)) (𝓝 ((s*Y 0).re)):=by
    change Tendsto (fun u=>dot (s*fieldSch a s Y u)
      (shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u))) _ _
    simpa [dot,Y] using dot_limit (F0.const_mul s) B
  have IR:=growing_tip ha hot K0 rt hs A
  have nn:∀u∈Ioo (0:ℝ) 1,(s*Y 0).re≤F u:=by
    intro u U
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT U.1] with x X
    exact mono ⟨X.1,X.2.trans U.2⟩ U X.2.le
  have nonpos:∀u∈Ioo (0:ℝ) 1,F u≤0:=by
    intro u U
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT U.2] with x X
    exact mono U ⟨U.1.trans X.1,X.2⟩ X.1.le
  have w:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have n:(s*Y 0).re≤0:=(nn _ w).trans (nonpos _ w)
  have strict:(s*Y 0).re<0:=by
    by_contra! h
    have eq:(s*Y 0).re=0:=le_antisymm n h
    have z:∀u∈Ioo (0:ℝ) 1,F u=0:=by
      intro u U
      have p:=nn u U;rw [eq] at p;exact le_antisymm (nonpos u U) p
    have fieldzero:∀u∈Ioo (0:ℝ) 1,Y u=0:=by
      intro u U
      have d:HasDerivAt F 0 u:=by
        apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
      by_contra y
      have yn:fieldSch a s Y u≠0:=mul_ne_zero (Complex.exp_ne_zero _) y
      have E:=energy_derivative ha hot K0 rt W U
      exact (mul_pos hs (density_pos ha hot K0 rt U yn)).ne' (E.unique d)
    have T:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (fieldzero u U).symm
    exact H (tendsto_nhds_unique (end_right A.fieldC) T)
  unfold response
  rw [mul_neg,Complex.neg_re]
  exact neg_pos.mpr strict

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
