import AdS4CFT3.DiskQESAngularRadialGeneralFeedback
import AdS4CFT3.DiskQESAngularRadialResponseEnergyLipschitz

/-!
# Stability of actual self-consistent small-source QES solutions
Consider two prescribed radial-represented state gradients
on the actual closed-chart height ball. If their pointwise
source-map difference in the true radial L² norm is at
most η uniformly on that ball, the actual self-consistent
source difference is at most η/(1−4εK), where K is the
first map's radial source Lipschitz constant. Consequently
the true physical height and weighted gradient solutions
are Lipschitz under a change of the supplied state force.
This is a small-source theorem for actual nonlinear
surfaces, not a global area H¹ coercivity assumption.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem radial_general_fixedpoint_height_difference {eps K L : ℝ}
    {F G : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (T : SmallRadialStateResponse eps L G)
    (v w : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t)
    (W : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (G w.1) t=radialClosedHeightExtension w.1 t):
    ‖v.1-w.1‖≤4*eps*radialAffineSourceNorm (F v.1-G w.1) := by
  have E:=S.epsPos.le
  have N:=radial_affine_source_norm_nonneg (F v.1-G w.1)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖v.1 t-w.1 t‖≤_
  rw [←radial_closed_height_extension_eq v.1 t.2,←radial_closed_height_extension_eq w.1 t.2,
    ←V t t.2,←W t t.2,Real.norm_eq_abs]
  exact actual_radial_affine_primitive_sup_lipschitz (radial_general_feedback_affine_source S v)
    (radial_general_feedback_affine_source T w) (S.halfSmall v) (T.halfSmall w) t.2

theorem radial_general_state_map_source_difference {eps K L : ℝ}
    {F G : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (T : SmallRadialStateResponse eps L G)
    {η : ℝ} (E : ∀w:RadialHeightBall,radialAffineSourceNorm (F w.1-G w.1)≤η)
    (v w : RadialHeightBall):
    radialAffineSourceNorm (F v.1-G w.1)≤K*‖v.1-w.1‖+η := by
  have A: F v.1-G w.1=(F v.1-F w.1)+(F w.1-G w.1):=by abel
  rw [A]
  exact (radial_source_norm_triangle ((S.sourceL2 v).sub (S.sourceL2 w))
    ((S.sourceL2 w).sub (T.sourceL2 w))).trans
      (add_le_add (S.sourceLipschitz v w) (E w))

theorem actual_radial_general_fixedpoint_source_stability {eps K L : ℝ}
    {F G : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (T : SmallRadialStateResponse eps L G)
    {η : ℝ} (E : ∀w:RadialHeightBall,radialAffineSourceNorm (F w.1-G w.1)≤η)
    (v w : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t)
    (W : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (G w.1) t=radialClosedHeightExtension w.1 t):
    radialAffineSourceNorm (F v.1-G w.1)≤η/(1-4*eps*K) := by
  have A:=radial_general_fixedpoint_height_difference S T v w V W
  have B:=radial_general_state_map_source_difference S T E v w
  have C:=mul_le_mul_of_nonneg_left A S.lipNonneg
  apply (le_div_iff₀ (sub_pos.mpr S.contraction)).mpr
  nlinarith only [B,C]

theorem actual_radial_general_fixedpoint_height_stability {eps K L : ℝ}
    {F G : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (T : SmallRadialStateResponse eps L G)
    {η : ℝ} (E : ∀w:RadialHeightBall,radialAffineSourceNorm (F w.1-G w.1)≤η)
    (v w : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t)
    (W : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (G w.1) t=radialClosedHeightExtension w.1 t):
    ‖v.1-w.1‖≤4*eps*η/(1-4*eps*K) := by
  have A:=radial_general_fixedpoint_height_difference S T v w V W
  have B:=actual_radial_general_fixedpoint_source_stability S T E v w V W
  exact A.trans ((mul_le_mul_of_nonneg_left B (mul_nonneg (by norm_num) S.epsPos.le)).trans_eq (by ring))

theorem actual_radial_general_fixedpoint_energy_stability {eps K L : ℝ}
    {F G : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (T : SmallRadialStateResponse eps L G)
    {η : ℝ} (E : ∀w:RadialHeightBall,radialAffineSourceNorm (F w.1-G w.1)≤η)
    (v w : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t)
    (W : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (G w.1) t=radialClosedHeightExtension w.1 t):
    let A:=radial_general_feedback_affine_source S v
    let B:=radial_general_feedback_affine_source T w
    ‖diskEnergyVector (radial_affine_graph_physical A)-diskEnergyVector (radial_affine_graph_physical B)‖≤
      sqrt (8*π/3)*eps*η/(1-4*eps*K) := by
  dsimp only
  have A:=actual_radial_affine_energy_lipschitz (radial_general_feedback_affine_source S v)
    (radial_general_feedback_affine_source T w) (S.halfSmall v) (T.halfSmall w)
  have B:=actual_radial_general_fixedpoint_source_stability S T E v w V W
  exact A.trans ((mul_le_mul_of_nonneg_left B (mul_nonneg (sqrt_nonneg _) S.epsPos.le)).trans_eq (by ring))

#print axioms actual_radial_general_fixedpoint_source_stability
#print axioms actual_radial_general_fixedpoint_height_stability
#print axioms actual_radial_general_fixedpoint_energy_stability
end AdS4CFT3.DiskQES.Angular
