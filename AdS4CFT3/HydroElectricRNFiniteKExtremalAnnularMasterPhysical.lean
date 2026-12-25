import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularUV
/-!
# Source-normalized actual extremal master curves

The analytic annular coefficients are realized by the strong
physical fields at each nonzero closed-causal frequency.
Normalization is by the actual nonvanishing boundary source;
uniqueness therefore identifies the coefficient of every
physical master with this same curve.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

theorem actual_axial_annular_unit {K c:ℝ} (K0:0≤K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight):
    ∃Y D:ℝ→ℂ,RegularEF 3 K c s Y D ∧ Y 0=1 ∧
      canonical s Y D=extAxialAnnularGreen K c s:=by
  let Z:=annularSelected (axialAnnularData K c) 1 s
  have A:SingleSolves s (w 3 s) (load 3 K c) 1 Z:=annular_selected_spec (axialAnnularData K c) 1 S
  let U:=reverseField Z
  let D:=axialReverseSlope K c s 1 Z
  have R:RegularEF 3 K c s U D:=axial_actual_regular S.1 (by simpa using S.2) A
  have Y0:U 0=annularUVField (axialAnnularData K c) 1 s:=by simp [U,reverseField,annularUVField,Z]
  have D0:D 0=annularUVSlope (axialAnnularData K c) 1 s:=by
    unfold D axialReverseSlope axialFilledSlope axialQ axialJ annularUVSlope
    simp [threshold_weight_boundary,threshold_p_boundary,Z,axialAnnularData]
  have n:=axial_annular_source_ne K0 rt S
  let g:ℂ:=(annularUVField (axialAnnularData K c) 1 s)⁻¹
  refine ⟨fun u=>g*U u,fun u=>g*D u,R.scale g,?_,?_⟩
  · change g*U 0=1
    rw [Y0,inv_mul_cancel₀ n]
  · unfold canonical extAxialAnnularGreen
    dsimp only
    rw [D0,Y0]
    dsimp [g]
    field_simp [n]

theorem actual_axial_annular_value {K c:ℝ} (K0:0≤K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight) {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c s Y D) (src:Y 0=1):
    canonical s Y D=extAxialAnnularGreen K c s:=by
  obtain ⟨U,E,B,u0,v⟩:=actual_axial_annular_unit K0 rt S
  rw [ext_axial_unit_response K0 rt S.1 (by simpa using S.2) A B u0,src,one_mul,v]

theorem actual_polar_annular_unit {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight):
    ∃Y D:ℝ→ℂ,Polar.Regular 3 K c s Y D ∧ Polar.robin K c s Y D=1 ∧
      Y 0=extPolarAnnularGreen K0 rt s:=by
  let Z:=annularSelected (polarAnnularData K0 rt) 1 s
  have A:SingleSolves s (w 3 s) (Polar.loadP 3 K c) 1 Z:=annular_selected_spec (polarAnnularData K0 rt) 1 S
  let U:=reverseField Z
  let D:=extReverseSlope K c s 1 Z
  have R:Polar.Regular 3 K c s U D:=ext_actual_regular K0 rt S.1 (by simpa using S.2) A
  have Y0:U 0=annularUVField (polarAnnularData K0 rt) 1 s:=by simp [U,reverseField,annularUVField,Z]
  have src:Polar.robin K c s U D=extPolarAnnularRobin K0 rt s:=by
    rw [polar_annular_source_identification,ext_actual_Robin (H:=1)]
    rfl
  have n:=polar_annular_source_ne K0 rt S
  let g:ℂ:=(extPolarAnnularRobin K0 rt s)⁻¹
  refine ⟨fun u=>g*U u,fun u=>g*D u,R.scale g,?_,?_⟩
  · rw [Polar.robin_scale,src,inv_mul_cancel₀ n]
  · change g*U 0=_
    rw [Y0]
    unfold g extPolarAnnularGreen
    ring

theorem actual_polar_annular_value {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight) {Y D:ℝ→ℂ}
    (A:Polar.Regular 3 K c s Y D) (src:Polar.robin K c s Y D=1):
    Y 0=extPolarAnnularGreen K0 rt s:=by
  obtain ⟨U,E,B,u0,v⟩:=actual_polar_annular_unit K0 rt S
  have h:=arbitrary_extremal_regular_unique K0 rt S.1 (by simpa using S.2) A B
    (src.trans u0.symm) (show (0:ℝ)∈Icc 0 1 by norm_num)
  exact h.trans v

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
