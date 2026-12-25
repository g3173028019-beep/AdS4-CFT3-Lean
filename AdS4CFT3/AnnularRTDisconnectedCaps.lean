import AdS4CFT3.AnnularRTOnShellDensity

/-!
# The disconnected competitor has finite area −2, at physical cutoff

A boundary circle of radius b bounds its vacuum totally geodesic
hemisphere. Directly pulling back the *same* spatial area functional
gives b/z², hence one regulated cap contributes b/δ−1 and two of
them contribute (b₁+b₂)/δ−2. There is no ambiguity about the additive
constant when comparing the connected and disconnected RT pairings.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def hemisphereR (b z : ℝ) := sqrt (b^2-z^2)
def hemisphereArea (b z : ℝ) := physicalArea (hemisphereR b z) z (deriv (hemisphereR b) z) 1
def disconnectedPhysical (b c δ : ℝ) :=
  (∫z in δ..b,hemisphereArea b z)+(∫z in δ..c,hemisphereArea c z)

theorem hemi_pos {b z : ℝ} (Z : z∈Ioo (0:ℝ) b) : 0<b^2-z^2 :=
  sub_pos.mpr (pow_lt_pow_left₀ Z.2 Z.1.le (by norm_num))

theorem hemisphereR_deriv {b z : ℝ} (Z : z∈Ioo (0:ℝ) b) : HasDerivAt (hemisphereR b) (-z/hemisphereR b z) z := by
  apply ((((hasDerivAt_id' z).fun_pow 2).const_sub (b^2)).sqrt (hemi_pos Z).ne').congr_deriv
  unfold hemisphereR; ring

theorem hemisphere_pullback {b z : ℝ} (Z : z∈Ioo (0:ℝ) b) : hemisphereArea b z=b/z^2 := by
  have g := hemi_pos Z
  have r : 0<hemisphereR b z := sqrt_pos.mpr g
  have rs : (hemisphereR b z)^2=b^2-z^2 := sq_sqrt g.le
  have bp := Z.1.trans Z.2
  rw [hemisphereArea,(hemisphereR_deriv Z).deriv,physicalArea]
  have e : sqrt ((-z/hemisphereR b z)^2+1^2)=b/hemisphereR b z := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg bp.le r.le)).mp
    rw [sq_sqrt (by positivity),div_pow,div_pow,neg_sq,one_pow]
    field_simp [r.ne']; nlinarith only [rs]
  rw [e]; field_simp [r.ne',Z.1.ne']

theorem hemisphere_regulated {b δ : ℝ} (p : 0<δ) (l : δ≤b) :
    (∫z in δ..b,hemisphereArea b z)=b/δ-1 := by
  have bp := p.trans_le l
  have E : (∫z in δ..b,hemisphereArea b z)=∫z in δ..b,b/z^2 := by
    simp only [intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun z Z=>hemisphere_pullback ⟨p.trans Z.1,Z.2⟩)
  have C : ContinuousOn (fun z:ℝ=>b/z^2) (uIcc δ b) := by
    rw [uIcc_of_le l]
    exact continuousOn_const.div (continuous_id.continuousOn.pow 2) (fun z Z=>pow_ne_zero 2 (p.trans_le Z.1).ne')
  have D (z : ℝ) (Z : z∈uIcc δ b) : HasDerivAt (fun x:ℝ=> -b/x) (b/z^2) z := by
    rw [uIcc_of_le l] at Z
    apply ((hasDerivAt_const z (-b)).div (hasDerivAt_id' z) (p.trans_le Z.1).ne').congr_deriv
    ring
  rw [E,intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  field_simp [bp.ne',p.ne']; ring

theorem disconnected_finite_exact {b c δ : ℝ} (p : 0<δ) (b0 : δ≤b) (c0 : δ≤c) :
    disconnectedPhysical b c δ-(b+c)/δ= -2 := by
  unfold disconnectedPhysical
  rw [hemisphere_regulated p b0,hemisphere_regulated p c0]; ring

theorem nested_caps_disjoint {b c : ℝ} (bp : 0<b) (bc : b<c) {z : ℝ} (hz : z∈Icc (0:ℝ) b) :
    hemisphereR b z<hemisphereR c z := by
  apply sqrt_lt_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hz.1 hz.2 2))
  exact sub_lt_sub_right (pow_lt_pow_left₀ bc bp.le (by norm_num)) _

#print axioms disconnected_finite_exact
end AdS4CFT3.AnnularRT
