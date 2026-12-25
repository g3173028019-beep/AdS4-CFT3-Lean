import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentBoundedSources
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSpecialRemoval
/-!
# Physical Maxwell Ward ratio of the bounded incoherent source
With the finite original metric/electric source projection,
the true common-normalization boundary electric field is
−(ik)c₊h₀/(8μ), with real k=μq and spatial derivative ik.
The physical longitudinal current equals (ik)s/K times
the actual density. This extracts a finite
longitudinal admittance for this mixed source projection,
not the electrodynamic conductivity at fixed metric.
The ratio of true boundary readouts is −s P₋; in the
diffusive regime its causal limit is η ell/(ell+D_inc).
-/
noncomputable section
set_option maxHeartbeats 240000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial HotShearHydro ComponentCompat

def incoherentElectricUV (F:PhysicalFamily) (h₀:ℂ):ℂ:=
  -F.spatialWave*(rootP F.a F.K:ℂ)*h₀/(8*(F.μ:ℂ))
def incoherentDensityUV (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h₀:ℂ):ℂ:=
  (rootP F.a F.K:ℂ)*(F.K:ℂ)*
    polarMinus (s:=s) F.apos.le F.hot F.Kpos S*h₀/(8*(F.μ:ℂ))
def incoherentCurrentUV (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h₀:ℂ):ℂ:=
  F.spatialWave*s/(F.K:ℂ)*incoherentDensityUV F S h₀

lemma incoherent_physical_voltage_ne (F:PhysicalFamily) {h₀:ℂ} (h0:h₀≠0):
    incoherentElectricUV F h₀≠0:=by
  have p:0<rootP F.a F.K:= lt_of_lt_of_le (by unfold c0;linarith [F.apos]) (roots_order F.apos.le F.Kpos.le).2.1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (physical_hot_wave_ne F)) (ofReal_ne_zero.mpr p.ne')) h0)
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr F.μpos.ne'))

theorem actual_hot_incoherent_mixed_admittance (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) {h₀:ℂ} (h0:h₀≠0):
    incoherentCurrentUV F S h₀/incoherentElectricUV F h₀=
      -s*polarMinus (s:=s) F.apos.le F.hot F.Kpos S:=by
  have D:=incoherent_physical_voltage_ne F h0
  apply (div_eq_iff D).mpr
  have k:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have n:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  unfold incoherentCurrentUV incoherentDensityUV incoherentElectricUV
  field_simp [k,n] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
