import AdS4CFT3.ThermalHairHomogeneousCompactLocalReadoutAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Nonsingular compact radial coefficients as local Banach readouts

The physical radial weights u^a, including negative powers
at the BF UV endpoint, need only be locally represented on
interior windows. The cutoff to a small compact interval
preserves the exact coefficient there while producing a
continuous global Banach profile. This permits actual
compact Einstein--KG coefficients without imposing fictitious
continuity at u=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace CompactLocalRealReadout
variable {t u:ℝ}

theorem radial (U:u∈Ioo (0:ℝ) 1) (f:ℝ→ℝ) (C:ContinuousOn f (Ioo (0:ℝ) 1)):
    CompactLocalRealReadout t u (fun _ x=>f x):=by
  let l:=u/2
  let h:=(u+1)/2
  have L:0<l:=by dsimp [l];linarith [U.1]
  have H:h<1:=by dsimp [h];linarith [U.2]
  have W:u∈Ioo l h:=by constructor <;> dsimp [l,h] <;> linarith [U.1,U.2]
  let q:PhysicalCompactInterval→ℝ:=fun x=>max l (min h x.1)
  have qC:Continuous q:=continuous_const.max (continuous_const.min continuous_subtypeVal)
  have range:∀x:PhysicalCompactInterval,q x∈Ioo (0:ℝ) 1:=by
    intro x
    exact ⟨L.trans_le (le_max_left _ _),(max_le (W.1.trans W.2).le (min_le_left _ _)).trans_lt H⟩
  let Q:RealCompactProfile:=⟨fun x=>f (q x),
    continuousOn_univ.mp (C.comp qC.continuousOn (fun x _=>range x))⟩
  refine ⟨⟨l,h,L.le,H.le,W,fun _=>Q,differentiableAt_const _,?_⟩⟩
  filter_upwards with s x hx
  change f x=f (max l (min h (clampedPhysicalCompactCoordinate x:ℝ)))
  rw [clampedPhysicalCompactCoordinate_val ⟨L.le.trans hx.1.le,hx.2.le.trans H.le⟩,
    min_eq_right hx.2.le,max_eq_right hx.1.le]

theorem coordinate (U:u∈Ioo (0:ℝ) 1):
    CompactLocalRealReadout t u (fun _ x=>x):=
  radial U id continuous_id.continuousOn

theorem sqrt (U:u∈Ioo (0:ℝ) 1):
    CompactLocalRealReadout t u (fun _ x=>Real.sqrt x):=
  radial U _ Real.continuous_sqrt.continuousOn

theorem rpow (U:u∈Ioo (0:ℝ) 1) (a:ℝ):
    CompactLocalRealReadout t u (fun _ x=>x^a):=by
  apply radial U _
  intro x hx
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hx.1.ne')).continuousWithinAt

end CompactLocalRealReadout

#print axioms CompactLocalRealReadout.radial
#print axioms CompactLocalRealReadout.rpow
end AdS4CFT3.Scalar.Thermal.Homogeneous
