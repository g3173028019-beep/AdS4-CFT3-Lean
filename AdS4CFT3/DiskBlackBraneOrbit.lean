import AdS4CFT3.DiskBlackBraneSlabStability

/-!
# A cutoff-independent shooting trajectory

Coherence glues the solutions on all positive floors into one true
cap-to-UV open trajectory. For each fixed interior cross section this
trajectory is Lipschitz in the tip parameter on the full closed range
[0,1], including the limiting horizon comparison datum.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def chooseShot (a q : ℝ) : ℝ→ℝ×ℝ := by
  classical
  exact if h:0<a ∧ a≤1 ∧ q∈Icc (0:ℝ) 1 then (exists_slab_shot h.1 h.2.1 h.2.2).choose else 0

theorem chooseShot_spec {a q : ℝ} (a0 : 0<a) (a1 : a≤1) (hq : q∈Icc (0:ℝ) 1) :
    SlabShot a q (chooseShot a q) := by
  classical
  unfold chooseShot; rw [dite_eq_left ⟨a0,a1,hq⟩]
  exact (exists_slab_shot a0 a1 hq).choose_spec

def capOrbit (q x : ℝ) : ℝ×ℝ := chooseShot ((1-x)/2) q x

theorem SlabShot.orbit_eq {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (hx : x∈Icc (0:ℝ) (1-a)) :
    capOrbit q x=A x := by
  let b := (1-x)/2
  have b0 : 0<b := by unfold b; linarith [hx.2,S.floorPositive]
  have b1 : b≤1 := by unfold b; linarith [hx.1]
  have bnd : x≤1-b := by unfold b; linarith [hx.2,S.floorPositive]
  have T := chooseShot_spec b0 b1 S.tipLoad
  let z := max a b
  have z1 : z≤1 := max_le S.floorLeOne b1
  have hX : x∈Icc (0:ℝ) (1-z) := ⟨hx.1,by have H : z≤1-x := max_le (by linarith [hx.2]) (by linarith); linarith⟩
  exact ((T.restrict (le_max_right _ _) z1).equal_on (S.restrict (le_max_left _ _) z1)) hX

theorem orbit_on_cut {a q : ℝ} (a0 : 0<a) (a1 : a≤1) (hq : q∈Icc (0:ℝ) 1) :
    EqOn (capOrbit q) (chooseShot a q) (Icc 0 (1-a)) := fun _ h=>(chooseShot_spec a0 a1 hq).orbit_eq h

theorem orbit_continuousOn {a q : ℝ} (a0 : 0<a) (a1 : a≤1) (hq : q∈Icc (0:ℝ) 1) :
    ContinuousOn (capOrbit q) (Icc 0 (1-a)) :=
  (chooseShot_spec a0 a1 hq).continuous.continuousOn.congr (orbit_on_cut a0 a1 hq)

theorem orbit_parameter_bound {a : ℝ} (a0 : 0<a) (a1 : a≤1) :
    ∃ L≥0, ∀ q∈Icc (0:ℝ) 1, ∀ r∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) (1-a),
      dist (capOrbit q x) (capOrbit r x)≤L*dist q r := by
  obtain ⟨L,L0,D⟩ := slab_dependence a0 a1
  refine ⟨L,L0,?_⟩
  intro q hq r hr x hx
  rw [orbit_on_cut a0 a1 hq hx,orbit_on_cut a0 a1 hr hx]
  exact D _ _ _ _ (chooseShot_spec a0 a1 hq) (chooseShot_spec a0 a1 hr) _ hx

theorem orbit_section_cont {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    ContinuousOn (fun q=>capOrbit q x) (Icc (0:ℝ) 1) := by
  obtain ⟨L,L0,D⟩ := orbit_parameter_bound (a:=1-x) (sub_pos.mpr hx.2) (by linarith [hx.1])
  apply (show LipschitzOnWith ⟨L,L0⟩ (fun q=>capOrbit q x) (Icc (0:ℝ) 1) from ?_).continuousOn
  exact LipschitzOnWith.of_dist_le_mul fun q hq r hr=>D q hq r hr x ⟨hx.1,by simp⟩

theorem orbit_tip {q : ℝ} (h : q∈Icc (0:ℝ) 1) : capOrbit q 0=(q,0) := by
  have S := chooseShot_spec (a:=(1:ℝ)/2) (by norm_num) (by norm_num) h
  exact (S.orbit_eq (show (0:ℝ)∈Icc 0 (1-1/2:ℝ) by norm_num)).trans S.tip

#print axioms orbit_parameter_bound
end AdS4CFT3.DiskThermal.BlackBrane
