import AdS4CFT3.EinsteinCornerQuarticAngle

/-!
# Quartic Einstein corner response in the actual CFT₃ opening angle

This coefficient survives the subtraction of the smooth C_T term.
It incorporates both the integrated O(u⁴) change in the surface
area and the O(u³) change in boundary angle; leaving out the latter
would even give the wrong sign. The result is specific to leading
two-derivative Einstein holography, not universal for all CFTs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def smoothReduced (u : ℝ) := ∫y in Ioi (0:ℝ),areaCore u y
def deficitRate (u : ℝ) := (π-opening u)/u

theorem restored_coefficient {u : ℝ} (U : 0<u) (L G : ℝ) :
    coefficient L G u⁻¹=L^2/(2*G)*u^2*smoothReduced u := by
  have H:=scaled_area_exact (inv_pos.mpr U); rw [inv_inv] at H
  change u⁻¹^2*finitePart u⁻¹=smoothReduced u at H
  unfold coefficient; rw [←H]; field_simp [U.ne'] <;> ring

theorem physical_quartic (L G : ℝ) :
    Tendsto (fun u:ℝ=>(coefficient L G u⁻¹-L^2/(8*π*G)*(π-opening u)^2)/(π-opening u)^4)
      (𝓝[>] (0:ℝ)) (𝓝 (5*L^2/(64*π^3*G))) := by
  let D:=deficitRate
  have delta : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 π):=smooth_deficit
  have ca : Tendsto (fun u=>(smoothReduced u-π/4)/u^2) (𝓝[>] (0:ℝ)) (𝓝 (-7*π/32)):=quartic_height_area
  have cb : Tendsto (fun u=>(D u-π)/u^2) (𝓝[>] (0:ℝ)) (𝓝 (-3*π/4)):=cubic_opening
  have B:=(ca.sub (((delta.add_const π).mul cb).div_const (4*π))).div (delta.pow 4) (pow_ne_zero 4 pi_pos.ne')
  have J:=B.const_mul (L^2/(2*G))
  have W : L^2/(2*G)*((-7*π/32-(π+π)*(-3*π/4)/(4*π))/π^4)=5*L^2/(64*π^3*G) := by
    by_cases g:G=0
    · simp [g]
    · field_simp [pi_pos.ne',g] <;> ring
  rw [W] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin,delta.eventually_ne pi_pos.ne'] with u (U:0<u) (dn:D u≠0)
  have v : π-opening u=D u*u := (div_mul_cancel₀ _ U.ne').symm
  change L^2/(2*G)*(((smoothReduced u-π/4)/u^2-(D u+π)*((D u-π)/u^2)/(4*π))/(D u)^4)=_
  rw [restored_coefficient U,v]
  by_cases g:G=0
  · simp [g]
  · field_simp [U.ne',dn,pi_pos.ne',g] <;> ring

theorem quartic_over_stress {L G : ℝ} (LP : 0<L) (GP : 0<G) :
    Tendsto (fun u:ℝ=>((coefficient L G u⁻¹-L^2/(8*π*G)*(π-opening u)^2)/(π-opening u)^4)/(3*L^2/(π^3*G)))
      (𝓝[>] (0:ℝ)) (𝓝 (5/192)) := by
  have H:=(physical_quartic L G).div_const (3*L^2/(π^3*G))
  have E : (5*L^2/(64*π^3*G))/(3*L^2/(π^3*G))=5/192 := by
    field_simp [LP.ne',GP.ne',pi_pos.ne'] <;> ring
  rwa [E] at H

#print axioms physical_quartic
#print axioms quartic_over_stress
end AdS4CFT3.EinsteinCorner
