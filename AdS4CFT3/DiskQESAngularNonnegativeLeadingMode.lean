import AdS4CFT3.DiskQESRadialCompactLeadingJets
import AdS4CFT3.DiskQESAngularPositiveMixedJets

/-!
# Nonnegative-frequency physical leading Green modes

The radial natural boundary current, exceptional dipole Green
kernel, and ordinary harmonics are the three distinct physical
normalizations. All have the same derivative-level cubic UV
anchoring and their exact regular homogeneous axis branch.
Zero-frequency leading height is constant near the center
instead of vanishing there; the spatial shape gradient does vanish.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure NonnegativeLeadingMode (n : ℕ) (j u : ℝ→ℝ) : Prop where
  source : InteriorSource j
  physical : MixedPhysicalModeResponse n j u
  exterior : ∃c:ℝ,∀ᶠ t in 𝓝[<] (1:ℝ),u t=c*U n t ∧ deriv u t=c*vel n t
  rimJets : ∃c:ℝ,Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (c/3)) ∧
    Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    Tendsto (fun t=>deriv (deriv u) t/t) (𝓝[>] (0:ℝ)) (𝓝 (2*c))

theorem PositiveLeadingMode.toNonnegative {n : ℕ} {j u : ℝ→ℝ} (S : PositiveLeadingMode n j u):
    NonnegativeLeadingMode n j u := ⟨S.source,S.physical,S.exterior,S.rimJets⟩

theorem NonnegativeLeadingMode.toPositive {n : ℕ} {j u : ℝ→ℝ} (S : NonnegativeLeadingMode n j u) (N : 0<n):
    PositiveLeadingMode n j u := ⟨S.source,N,S.physical,S.exterior,S.rimJets⟩

def nonnegativeLeadingResponse (n : ℕ) (j : ℝ→ℝ) : ℝ→ℝ :=
  if n=0 then displacement j else positiveLeadingResponse n j

theorem actual_nonnegative_leading_mode (n : ℕ) {j : ℝ→ℝ} (J : InteriorSource j):
    NonnegativeLeadingMode n j (nonnegativeLeadingResponse n j) := by
  by_cases E:n=0
  · subst n
    unfold nonnegativeLeadingResponse
    rw [if_pos rfl]
    refine ⟨J,radial_compact_leading_physical J,⟨displacement j 1,?_⟩,
      ⟨-tailMean j 0,radial_compact_rim_height_jet J,radial_compact_rim_first_jet J,radial_compact_rim_second_jet J⟩⟩
    filter_upwards [radial_compact_axis_exterior_constant J] with t T
    norm_num only [Nat.cast_zero]
    have Z:U 0 t=1:=by unfold U B;norm_num
    have V:vel 0 t=0:=by unfold vel;norm_num
    rw [Z,V,mul_one,mul_zero]
    exact T
  · unfold nonnegativeLeadingResponse;rw [if_neg E]
    exact (actual_positive_leading_mode (Nat.pos_of_ne_zero E) J).toNonnegative

theorem radial_factor_slope_eventual {j u : ℝ→ℝ} (S : NonnegativeLeadingMode 0 j u):
    ∀ᶠ t in 𝓝[<] (1:ℝ),deriv u t=0 := by
  obtain ⟨c,H⟩:=S.exterior
  filter_upwards [H] with t T
  rw [T.2]
  unfold vel;norm_num

#print axioms actual_nonnegative_leading_mode
#print axioms radial_factor_slope_eventual
end AdS4CFT3.DiskQES.Angular
