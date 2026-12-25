import AdS4CFT3.EinsteinCornerPhysicalQuartic
import AdS4CFT3.EinsteinCornerSSAQuartic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First strict separation of the Einstein corner from the CFT₃ SSA envelope

The two observables have the *same* leading smooth-angle coefficient.
The exact difference first appears at order δ⁴. With the independently
calibrated holographic stress normalization it is (15−π²)C_T/576,
strictly positive. This is a near-straight-angle statement, not an
all-angle proof of boosted strong subadditivity from the wedge ODE.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.AngularSSA

theorem true_deficit_to_right :
    Tendsto (fun u:ℝ=>π-opening u) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have H:=smooth_deficit
  have I : Tendsto (fun u:ℝ=>u) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)):=nhdsWithin_le_nhds
  have D:=(H.mul I); rw [mul_zero] at D
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · apply D.congr'; filter_upwards [self_mem_nhdsWithin] with u (U:0<u)
    exact div_mul_cancel₀ _ U.ne'
  · filter_upwards [self_mem_nhdsWithin,H.eventually_const_lt pi_pos] with u (U:0<u) V
    exact (div_pos_iff.mp V).elim (fun p=>p.1) (fun p=>False.elim ((not_lt_of_ge U.le) p.2))

theorem actual_gap {L G : ℝ} (LP : 0<L) (GP : 0<G) :
    Tendsto (fun u:ℝ=>(coefficient L G u⁻¹-lowerShape (L^2/(8*π*G)) (opening u))/
      ((π-opening u)^4*(3*L^2/(π^3*G)))) (𝓝[>] (0:ℝ)) (𝓝 ((15-π^2)/576)) := by
  let σ:=L^2/(8*π*G)
  let c:=3*L^2/(π^3*G)
  have E:=(envelope_angle_expansion σ).comp true_deficit_to_right
  have D:=((physical_quartic L G).sub E).div_const c
  have S : (5*L^2/(64*π^3*G)-σ/24)/c=(15-π^2)/576 := by
    unfold σ c; field_simp [pi_ne_zero,LP.ne',GP.ne'] <;> ring
  rw [S] at D; apply D.congr; intro u
  dsimp only [Function.comp_apply]; rw [sub_sub_cancel]
  unfold σ c; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem strict_near_straight {L G : ℝ} (LP : 0<L) (GP : 0<G) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),lowerShape (L^2/(8*π*G)) (opening u)<coefficient L G u⁻¹ := by
  have p : 0<(15-π^2)/576 := by
    have h:=mul_self_lt_mul_self pi_pos.le pi_lt_d2
    nlinarith only [h]
  filter_upwards [(actual_gap LP GP).eventually_const_lt p] with u H
  have K : 0≤(π-opening u)^4*(3*L^2/(π^3*G)) := by positivity
  exact sub_pos.mp ((div_pos_iff.mp H).elim (fun E=>E.1) (fun E=>False.elim (K.not_gt E.2)))

#print axioms actual_gap
#print axioms strict_near_straight
end AdS4CFT3.EinsteinCorner.AngularSSA
