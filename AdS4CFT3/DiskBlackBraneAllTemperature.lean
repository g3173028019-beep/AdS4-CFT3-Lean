import AdS4CFT3.DiskBlackBraneAllMass
import AdS4CFT3.DiskBlackBraneHorizonDensity
import AdS4CFT3.DiskBlackBraneOnShellEntropy

/-!
# Unconditional low- and high-temperature entropy of the same RT disk

The conditional horizon law now applies to a physical solution at
every mass. Both the vacuum relative-entropy coefficient and the
horizon-volume coefficient refer to a single, uniquely determined
classical disk observable.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def physicalDisk (m : ℝ) : (ℝ→ℝ)×(ℝ→ℝ) := by
  classical
  exact if h:∃ w:(ℝ→ℝ)×(ℝ→ℝ), Extremal m w.1 w.2 then h.choose else 0

theorem physical_disk_regular {m : ℝ} (hm : 0≤m) : Extremal m (physicalDisk m).1 (physicalDisk m).2 := by
  obtain ⟨u,p,S⟩ := all_mass_disk_exists hm
  have h : ∃ w:(ℝ→ℝ)×(ℝ→ℝ), Extremal m w.1 w.2 := ⟨(u,p),S⟩
  unfold physicalDisk; rw [dite_eq_left h]; exact h.choose_spec

theorem physical_disk_area {m : ℝ} (hm : 0≤m) :
    excessArea m (physicalDisk m).1 (physicalDisk m).2=onShellArea m :=
  (onShellArea_eq hm (physical_disk_regular hm)).symm

theorem physical_minimum {m : ℝ} (hm : 0<m) {u p : ℝ→ℝ} (H : Competitor m u p) :
    onShellArea m≤excessArea m u p ∧ (onShellArea m=excessArea m u p →
      EqOn (physicalDisk m).1 u (Icc 0 1) ∧ EqOn (physicalDisk m).2 p (Ioc 0 1)) := by
  rw [←physical_disk_area hm.le]
  exact ⟨least_area (physical_disk_regular hm.le) H hm,least_area_rigid (physical_disk_regular hm.le) H hm⟩

theorem physical_horizon_area :
    Tendsto (fun m=>onShellArea m/m^(2/3:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have H := horizon_area_ratio (m:=fun m:ℝ=>m) (u:=fun m=>(physicalDisk m).1) (p:=fun m=>(physicalDisk m).2)
    tendsto_id (by filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm; exact physical_disk_regular hm)
  apply H.congr'; filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
  rw [physical_disk_area hm]

def onShellEntropy (L G m : ℝ) : ℝ := 2*π*L^2/(4*G)*(onShellArea m-1)

theorem physical_horizon_entropy_density {L G M : ℝ} (hM : 0<M) (hG : 0<G) :
    Tendsto (fun R=>onShellEntropy L G (M*R^3)/(π*R^2)) atTop (𝓝 (L^2*M^(2/3:ℝ)/(4*G))) := by
  have H := horizon_entropy_density (L:=L) (u:=fun R=>(physicalDisk (M*R^3)).1) (p:=fun R=>(physicalDisk (M*R^3)).2) hM hG
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with R h; exact physical_disk_regular (mul_nonneg hM.le (pow_nonneg h 3)))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  unfold renEntropy onShellEntropy
  rw [physical_disk_area (mul_nonneg hM.le (pow_nonneg hR 3))]

theorem horizon_finite_error {m : ℝ} (hm : 512≤m) :
    1/2-8/m^(2/9:ℝ) ≤ onShellArea m/m^(2/3:ℝ) ∧
      onShellArea m/m^(2/3:ℝ)≤1/2+4/m^(1/9:ℝ) := by
  have mp : 0≤m := by linarith
  rw [←physical_disk_area mp]; exact normalized_remainder hm (physical_disk_regular mp)

#print axioms physical_horizon_entropy_density
#print axioms physical_minimum
end AdS4CFT3.DiskThermal.BlackBrane
