import AdS4CFT3.DiskBlackBraneShapeStability
import AdS4CFT3.DiskBlackBraneRenormalized

/-!
# One actual family on a common small-mass interval

Choice only selects fixed-point witnesses already proved to exist. All
height/slope observables and all areas are independent of that choice
by exterior uniqueness. Fields away from the interval have no physical
meaning and never enter a limit.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def chartHeight (A : ℝ→ℝ×ℝ) (t : ℝ) := (A t).1
def chartSlope (m : ℝ) (A : ℝ→ℝ×ℝ) (t : ℝ) := jetV (t,m,A t)

structure SmallDiskBranch (ε C : ℝ) where
  state : ℝ→ℝ→ℝ×ℝ
  positive : 0<ε
  atMostOne : ε≤1
  errorNonneg : 0≤C
  continuous : ∀ m∈Icc (0:ℝ) ε, Continuous (state m)
  tube : ∀ m∈Icc (0:ℝ) ε, ∀ t∈Icc (0:ℝ) 1, (t,m,state m t)∈vacuumTube
  extremal : ∀ m∈Icc (0:ℝ) ε, Extremal m (chartHeight (state m)) (chartSlope m (state m))
  error : ∀ m∈Icc (0:ℝ) ε, ∀ t∈Icc (0:ℝ) 1, dist (state m t) (tangentState m t)≤C*m^2

theorem actual_small_branch : ∃ ε C, Nonempty (SmallDiskBranch ε C) := by
  classical
  obtain ⟨b,bp,δ,dp,W⟩ := small_mass_window
  obtain ⟨c,c0,R⟩ := tangent_field_residual
  let ε := min (min δ (b/3)) 1
  have ep : 0<ε := lt_min (lt_min dp (by positivity)) zero_lt_one
  have e1 : ε≤1 := min_le_right _ _
  have d1 : ε≤δ := (min_le_left _ _).trans (min_le_left _ _)
  have b1 : ε≤b/3 := (min_le_left _ _).trans (min_le_right _ _)
  have P (m : ℝ) (hm : m∈Icc (0:ℝ) ε) : ∃ A : ℝ→ℝ×ℝ, Continuous A ∧
      (∀ t∈Icc (0:ℝ) 1, (t,m,A t)∈vacuumTube) ∧ Extremal m (chartHeight A) (chartSlope m A) ∧
      ∀ t∈Icc (0:ℝ) 1, dist (A t) (tangentState m t)≤(2*c)*m^2 := by
    have win := W m ⟨hm.1,hm.2.trans d1⟩
    have mb : 3*m≤b := by linarith [hm.2.trans b1]
    obtain ⟨A,F,cA,cF,H⟩ := boundary_fixed_path win
    have E := boundary_path_tangent_bound win mb c0 cA cF H (R m win.mass (mb.trans win.unitBound))
    exact ⟨A,cA,fun t ht=>⟨ht,win.mass,by simpa only [mem_closedBall,dist_zero_right] using ((H t ht).1.trans win.unitBound)⟩,
      extremal_of_boundary_path win cA cF H,fun t ht=>(E t ht).1⟩
  let A (m : ℝ) := if h:m∈Icc (0:ℝ) ε then (P m h).choose else fun _:ℝ=>(0:ℝ×ℝ)
  have spec (m : ℝ) (hm : m∈Icc (0:ℝ) ε) : Continuous (A m) ∧
      (∀ t∈Icc (0:ℝ) 1, (t,m,A m t)∈vacuumTube) ∧ Extremal m (chartHeight (A m)) (chartSlope m (A m)) ∧
      ∀ t∈Icc (0:ℝ) 1, dist (A m t) (tangentState m t)≤(2*c)*m^2 := by
    simpa only [A,dite_eq_left hm] using (P m hm).choose_spec
  exact ⟨ε,2*c,⟨⟨A,ep,e1,by positivity,fun m hm=>(spec m hm).1,fun m hm=>(spec m hm).2.1,
    fun m hm=>(spec m hm).2.2.1,fun m hm=>(spec m hm).2.2.2⟩⟩⟩

theorem SmallDiskBranch.norm_le {ε C : ℝ} (B : SmallDiskBranch ε C) {m t : ℝ}
    (hm : m∈Icc (0:ℝ) ε) (ht : t∈Icc (0:ℝ) 1) : ‖B.state m t‖≤(C+3)*m := by
  have T := dist_triangle (B.state m t) (tangentState m t) 0
  rw [dist_zero_right,dist_zero_right] at T
  have m1 := hm.2.trans B.atMostOne
  have q : m^2≤m := by nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr m1)]
  linarith [mul_le_mul_of_nonneg_left q B.errorNonneg,B.error m hm t ht,tangentState_norm ht hm.1]

theorem SmallDiskBranch.same_area {ε C : ℝ} (B : SmallDiskBranch ε C) {m : ℝ} (hm : m∈Icc (0:ℝ) ε)
    {u p : ℝ→ℝ} (s : Extremal m u p) :
    excessArea m u p=excessArea m (chartHeight (B.state m)) (chartSlope m (B.state m)) := by
  obtain ⟨ue,pe⟩ := extremal_unique s (B.extremal m hm) hm.1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards with t ht
  unfold excessDensity
  rw [ue (Ioc_subset_Icc_self ht),pe ht]

#print axioms actual_small_branch
end AdS4CFT3.DiskThermal.BlackBrane
