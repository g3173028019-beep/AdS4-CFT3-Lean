import AdS4CFT3.DiskBlackBraneAllTemperature

/-!
# Order of the physical turning-point depths

A boundary mass fixes the unique subhorizon tip load; two tips with
the same mass would reconstruct the same disk, whose load at its axis
equals both tips. The shooting map is consequently strictly increasing.
Its inverse gives the depth in horizon units and tends to one as the
disk becomes large, without a priori assumptions on a solution family.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem tip_reconstructs_load {q : ℝ} (h : q∈Ioo (0:ℝ) 1) :
    load (boundaryMass q) 1 (shotHeight q 1)=q := by
  have L := orbit_load h (t:=1) ⟨zero_lt_one,le_rfl⟩
  simpa only [rayState,sub_self,orbit_tip ⟨h.1.le,h.2.le⟩] using L

theorem boundaryMass_inj : InjOn boundaryMass (Ico (0:ℝ) 1) := by
  intro q hq r hr eq
  rcases eq_or_lt_of_le hq.1 with z|qp
  · subst q; rw [boundaryMass_zero] at eq; linarith [boundaryMass_ge_tip hr,hr.1]
  rcases eq_or_lt_of_le hr.1 with z|rp
  · subst r; rw [boundaryMass_zero] at eq; linarith [boundaryMass_ge_tip hq]
  have qh : q∈Ioo (0:ℝ) 1 := ⟨qp,hq.2⟩
  have rh : r∈Ioo (0:ℝ) 1 := ⟨rp,hr.2⟩
  have T := tip_disk_extremal rh; rw [←eq] at T
  have ue := (extremal_unique (tip_disk_extremal qh) T (hq.1.trans (boundaryMass_ge_tip hq))).1
  have h1 := ue (show (1:ℝ)∈Icc 0 1 by norm_num)
  calc
    q = load (boundaryMass q) 1 (shotHeight q 1) := (tip_reconstructs_load qh).symm
    _ = load (boundaryMass r) 1 (shotHeight r 1) := by rw [eq,h1]
    _ = r := tip_reconstructs_load rh

theorem boundaryMass_strictMono : StrictMonoOn boundaryMass (Ico (0:ℝ) 1) := by
  intro q hq r hr qr
  by_contra hn
  have ub := le_of_not_gt hn
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc hq.1 (boundaryMass_continuous hq.2)
    (show boundaryMass r∈Icc (boundaryMass 0) (boundaryMass q) by rw [boundaryMass_zero]; exact ⟨hr.1.trans (boundaryMass_ge_tip hr),ub⟩)
  have sr := boundaryMass_inj ⟨hs.1,hs.2.trans_lt hq.2⟩ hr h
  linarith [hs.2]

/-- Actual horizon-normalized cube of the turning depth z_tip/z_h. -/
def physicalTip (m : ℝ) := load m 1 ((physicalDisk m).1 1)

theorem physicalTip_eq {q : ℝ} (h : q∈Ioo (0:ℝ) 1) : physicalTip (boundaryMass q)=q := by
  have eq := (extremal_unique (physical_disk_regular (h.1.le.trans (boundaryMass_ge_tip ⟨h.1.le,h.2⟩))) (tip_disk_extremal h)
    (h.1.le.trans (boundaryMass_ge_tip ⟨h.1.le,h.2⟩))).1
  unfold physicalTip; rw [eq (show (1:ℝ)∈Icc 0 1 by norm_num),tip_reconstructs_load h]

theorem physicalTip_inverse {m : ℝ} (hm : 0<m) :
    physicalTip m∈Ioo (0:ℝ) 1 ∧ boundaryMass (physicalTip m)=m := by
  obtain ⟨q,hq,rfl⟩ := shoot_prescribed_mass hm
  rw [physicalTip_eq hq]; exact ⟨hq,rfl⟩

theorem physicalTip_zero : physicalTip 0=0 := by simp [physicalTip,load]

theorem physicalTip_strictMono : StrictMonoOn physicalTip (Ici 0) := by
  intro m hm n hn mn
  change 0≤m at hm
  have n0 : 0<n := lt_of_le_of_lt hm mn
  rcases eq_or_lt_of_le hm with e|m0
  · subst m; rw [physicalTip_zero]; exact (physicalTip_inverse n0).1.1
  have M := physicalTip_inverse m0; have N := physicalTip_inverse n0
  apply lt_of_not_ge; intro h
  have nw := boundaryMass_strictMono.monotoneOn (show physicalTip n∈Ico (0:ℝ) 1 from ⟨N.1.1.le,N.1.2⟩)
    (show physicalTip m∈Ico (0:ℝ) 1 from ⟨M.1.1.le,M.1.2⟩) h
  rw [N.2,M.2] at nw; exact mn.not_ge nw

theorem physicalTip_horizon : Tendsto physicalTip atTop (𝓝 (1:ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    rcases lt_or_ge r 0 with neg|r0
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with m h
      exact neg.trans (physicalTip_inverse h).1.1
    · have br : 0≤boundaryMass r := r0.trans (boundaryMass_ge_tip ⟨r0,hr⟩)
      filter_upwards [eventually_gt_atTop (boundaryMass r)] with m h
      have M := physicalTip_inverse (br.trans_lt h)
      by_contra n
      have X := boundaryMass_strictMono.monotoneOn (show physicalTip m∈Ico (0:ℝ) 1 from ⟨M.1.1.le,M.1.2⟩)
        (show r∈Ico (0:ℝ) 1 from ⟨r0,hr⟩) (le_of_not_gt n)
      rw [M.2] at X; exact h.not_ge X
  · intro r hr
    filter_upwards [eventually_gt_atTop (0:ℝ)] with m h
    exact (physicalTip_inverse h).1.2.trans hr

#print axioms physicalTip_horizon
#print axioms boundaryMass_strictMono
end AdS4CFT3.DiskThermal.BlackBrane
