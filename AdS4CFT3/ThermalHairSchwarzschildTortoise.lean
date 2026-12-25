import AdS4CFT3.ThermalHairModeEnergyFlux

/-!
# The nonextremal tortoise coordinate of the physical bald saddle

The coefficient of the horizon logarithm is the inverse *physical*
blackening slope, not a free exponent. We subtract its simple pole
from 1/F algebraically before integrating; the remainder is regular
all the way to the horizon. The harmless continuation below R is
constant and enters no exterior observable.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qSchwTipSlope (R : ℝ) := (3*R^2-1)/R

def qSchwHorizonQuad (R x : ℝ) := x^2+x*R+R^2-1

def qSchwTortoiseRem (R r : ℝ) :=
  (-(R*(max R r))+R^2-1)/((3*R^2-1)*qSchwHorizonQuad R (max R r))

def qSchwTortoiseRegular (R r : ℝ) := ∫ x in R..r, qSchwTortoiseRem R x

def qSchwTortoise (R r : ℝ) := (qSchwTipSlope R)⁻¹*Real.log (r-R)+qSchwTortoiseRegular R r

lemma qSchwTipSlope_pos {R : ℝ} (P : 0<R) (N : 1<3*R^2) : 0<qSchwTipSlope R :=
  div_pos (sub_pos.mpr N) P

lemma qSchwHorizonQuad_pos {R r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R≤r) :
    0<qSchwHorizonQuad R r := by
  unfold qSchwHorizonQuad
  nlinarith [mul_nonneg (sub_nonneg.mpr U) (show 0≤r+2*R by linarith)]

lemma qSchwTortoiseRem_cont {R : ℝ} (P : 0<R) (N : 1<3*R^2) : Continuous (qSchwTortoiseRem R) := by
  have X : Continuous (fun r : ℝ=> max R r) := continuous_const.max continuous_id
  apply Continuous.div (((continuous_const.mul X).neg.add continuous_const).sub continuous_const)
    (continuous_const.mul ((((X.pow 2).add (X.mul continuous_const)).add continuous_const).sub continuous_const))
  intro r
  exact (mul_pos (sub_pos.mpr N) (qSchwHorizonQuad_pos P N (le_max_left R r))).ne'

/-- The subtracted pole is removable with no absolute-value estimates. -/
theorem qSchwTortoise_pole_split {R r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    (qSchwTipSlope R)⁻¹*(r-R)⁻¹+qSchwTortoiseRem R r=(qSchwF R r)⁻¹ := by
  rw [qSchwF_factor (P.trans U).ne']; unfold qSchwTortoiseRem qSchwTipSlope
  rw [max_eq_right U.le]
  have B := (qSchwHorizonQuad_pos P N U.le).ne'
  unfold qSchwHorizonQuad at B ⊢
  set Q := r^2+r*R+R^2-1 with eQ
  have b:3*R^2-1≠0:=sub_ne_zero.mpr N.ne'
  set k:=3*R^2-1 with ek
  have d:r-R≠0:=sub_ne_zero.mpr U.ne'
  set t:=r-R with et
  rw [inv_div,inv_div]
  field_simp [B,b,d]; rw [eQ,ek,et]; ring

lemma qSchwTortoiseRegular_jet {R : ℝ} (P : 0<R) (N : 1<3*R^2) (r : ℝ) :
    HasDerivAt (qSchwTortoiseRegular R) (qSchwTortoiseRem R r) r := by
  have C:=qSchwTortoiseRem_cont P N
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

lemma qSchwTortoiseRegular_horizon {R : ℝ} (P : 0<R) (N : 1<3*R^2) :
    Tendsto (qSchwTortoiseRegular R) (𝓝[>]R) (𝓝 0) := by
  simpa only [qSchwTortoiseRegular,intervalIntegral.integral_same] using
    ((qSchwTortoiseRegular_jet P N R).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi R)))

theorem qSchwTortoise_jet {R r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    HasDerivAt (qSchwTortoise R) (qSchwF R r)⁻¹ r := by
  have L:HasDerivAt (fun x : ℝ=>Real.log (x-R)) ((r-R)⁻¹) r := by
    simpa [one_div] using (((hasDerivAt_id' r).sub_const R).log (sub_pos.mpr U).ne')
  exact ((L.const_mul _).add (qSchwTortoiseRegular_jet P N r)).congr_deriv (qSchwTortoise_pole_split P N U)

theorem qSchwTortoise_horizon {R : ℝ} (P : 0<R) (N : 1<3*R^2) :
    Tendsto (qSchwTortoise R) (𝓝[>]R) atBot := by
  have I : Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have J : Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝 (R-R)) :=
        (continuousAt_id.sub (continuousAt_const (y:=R))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using J
    · filter_upwards [self_mem_nhdsWithin] with x h using sub_pos.mpr (show R<x from h)
  have L:=Real.tendsto_log_nhdsGT_zero.comp I
  have A:=L.const_mul_atBot (inv_pos.mpr (qSchwTipSlope_pos P N))
  exact A.atBot_add (qSchwTortoiseRegular_horizon P N)

theorem qSchwTortoise_strictMono {R : ℝ} (P : 0<R) (N : 1<3*R^2) :
    StrictMonoOn (qSchwTortoise R) (Ioi R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi R)
  · exact fun r h=>(qSchwTortoise_jet P N h).continuousAt.continuousWithinAt
  · intro r h
    rw [(qSchwTortoise_jet P N (interior_subset h)).deriv]
    exact inv_pos.mpr (qSchwF_pos P N (interior_subset h))

#print axioms qSchwTortoise_jet
#print axioms qSchwTortoise_horizon
end
end AdS4CFT3.Scalar.Thermal
