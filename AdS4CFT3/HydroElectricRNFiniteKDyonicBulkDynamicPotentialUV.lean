import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkScaledPhysicalGraph
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStaticLabTrace
/-!
# Actual nonzero-frequency lab potential and density traces

The true rotated Maxwell/Bianchi equations, not only a
boundary Ward assignment, express density and magnetic
induction through the actual lab currents and electric
fields. At s≠0 and k≠0 the actual A_x=0 potential and
density limits obey A_t=E_x/(ik), A_y=−E_y/s and
ρ=−ik J_x/s. This is the physical bridge between the
checked dynamic source graph and the static-potential
coordinate Euclidean limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.Extremal

theorem actual_dynamic_bulk_potential_density_traces (F:ExtremePhysicalFamily) {s:ℂ} (s0:s≠0)
    {C CD:ℝ→Pair} (M:ActualMaxwellBianchiOn s F.k C CD)
    {ex ey jx jy:ℂ} (U:ActualScaledLabUV F.μ C ex ey jx jy):
    ActualStaticBulkUV F C (ex/F.k) (-ey/s) (-F.k/s*jx) jy:=by
  have k0:=physical_k_ne F
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μ0.ne'
  refine ⟨U.ex.div_const F.k,?_,?_,U.jy⟩
  · apply (U.ey.neg.div_const s).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u H
    have B: s*(C u).F.xy-F.k*(C u).F.vy=0:=(M.Bianchi u H).vzy
    unfold scaledBulkEy staticBulkAy Ey magnetic
    field_simp [n0,s0,k0]
    linear_combination (norm:=ring) -B
  · apply (U.jx.const_mul (-F.k/s)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u H
    have E:=M.Maxwell u H 1
    have E':s*(C u).J.vu-F.k*(C u).J.ux=0:=by
      simpa [divMode,entry,sub_eq_add_neg] using E
    unfold scaledBulkJx staticBulkRho Jx rho
    field_simp [n0,s0]
    linear_combination (norm:=ring) E'

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
