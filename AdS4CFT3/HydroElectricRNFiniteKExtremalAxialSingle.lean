import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSingleFixedPoint
/-!
# Extremal axial incoming solution, including homogeneous modes

The finite-momentum polar rational potential is not the axial
master potential. The exact axial load V(a,K,c,u) is polynomial
and remains smooth at K=0. At a=3 the same single-integral
contraction therefore works at both homogeneous physical roots,
as well as at every finite K. No hot-lapse bound is invoked.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma axial_load_continuous (K c:ℝ):Continuous (load 3 K c):=by
  unfold load V
  fun_prop
lemma axial_ext_patch (K c:ℝ) {s:ℂ} (S:0≤s.re):
    ∃M:ℝ,Jost.Patch 0 1 1 M (w 3 s) (load 3 K c) id:=by
  have C:ContinuousOn (load 3 K c) (Icc 0 1):=(axial_load_continuous K c).continuousOn
  obtain ⟨M,H⟩:=isCompact_Icc.bddAbove_image C.norm
  refine ⟨max M 0,by norm_num,by norm_num,le_max_right _ _,?_,
    C.mono Ioc_subset_Icc_self,continuous_id.continuousOn,?_,ext_weight_order S,?_,?_⟩
  · intro x X;exact (ext_weightD X s).continuousAt.continuousWithinAt
  · intro x _;exact w_nonzero 3 s x
  · intro x X;exact (H ⟨x,⟨X.1.le,X.2⟩,rfl⟩).trans (le_max_left _ _)
  · intro x X;simp

theorem actual_axial_extremal_incoming (K c:ℝ) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    (H:ℂ):
    ∃Y:ℝ→ℂ,SingleSolves s (w 3 s) (load 3 K c) H Y∧
      Y 0=H∧∀Z:ℝ→ℂ,SingleSolves s (w 3 s) (load 3 K c) H Z→EqOn Z Y (Icc 0 1):=by
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  obtain ⟨Y,A⟩:=single_exists P s0 H
  exact ⟨Y,A,A.horizon,fun Z B=>single_unique P s0 B A⟩

lemma homogeneous_optical_load (x:ℝ):load 3 0 0 x=(12:ℂ)*(1-(x:ℂ))^2:=by
  unfold load V
  push_cast
  ring
lemma homogeneous_shear_load (x:ℝ):load 3 0 (c0 3) x=-(12:ℂ)*x*(1-(x:ℂ)):=by
  unfold load V c0
  push_cast
  ring

/-- Both degenerate-momentum physical masters admit the actual
nonzero-frequency extremal horizon-normalized Volterra field. -/
theorem homogeneous_extremal_pair {s:ℂ} (S:0≤s.re) (s0:s≠0) (H1 H2:ℂ):
    ∃Y Z:ℝ→ℂ,
      SingleSolves s (w 3 s) (load 3 0 0) H1 Y∧
      SingleSolves s (w 3 s) (load 3 0 (c0 3)) H2 Z∧Y 0=H1∧Z 0=H2:=by
  obtain ⟨Y,A,Y0,_⟩:=actual_axial_extremal_incoming 0 0 S s0 H1
  obtain ⟨Z,B,Z0,_⟩:=actual_axial_extremal_incoming 0 (c0 3) S s0 H2
  exact ⟨Y,Z,A,B,Y0,Z0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
