import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticIRRegularity
/-!
# Ordinary horizon derivative obstruction for every actual static plus branch

The true unique decaying Robin BVP and the sharp extremal
IR exponent together imply that every nonzero-source actual
positive-momentum plus-root solution below K=24 fails to
have a finite ordinary left horizon derivative. No choice
of its otherwise irrelevant filled endpoint value can
evade the obstruction.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremeOuter

theorem actual_static_plus_no_ordinary_tip {K:ℝ} (K0:0<K) (K24:K<24)
    {R:ℂ} (R0:R≠0) {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K (rootP 3 K) Y D P)
    (src:P 0+((rootP 3 K/K:ℝ):ℂ)*Y 0=R):
    ∀d:ℂ,¬HasDerivWithinAt Y d (Iic 1) 1:=by
  have rt:rootEq 3 K (rootP 3 K):=(roots (by norm_num:0≤(3:ℝ)) K0.le).1
  obtain ⟨X,E,Q,C,B,hsrc,L,n,uniq⟩:=actual_unique_static_polar_outer K0 rt (lp_pos K0) (lp_mass K0) R
  have H:EqOn Y X (Ico 0 1):=(uniq Y D P A src).1
  have T:Tendsto (fun u=>Y u/((1-u)^lp K:ℝ)) (𝓝[<](1:ℝ)) (𝓝 C):=by
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    rw [H ⟨U.1.le,U.2⟩]
  intro d D0
  have Y1:Y 1=0:=tendsto_nhds_unique ((D0.continuousWithinAt.mono Iio_subset_Iic_self).tendsto) A.irY
  exact static_sublinear_no_horizon_derivative (lp_pos K0) ((ext_plus_static_exponent_lt_one K0).mpr K24)
    (fun e=>R0 (n.mp e)) Y1 T d D0

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
