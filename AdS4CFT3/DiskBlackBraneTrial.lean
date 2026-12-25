import AdS4CFT3.DiskBlackBraneMinimum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# An explicit admissible disk at arbitrary thermal mass

The algebraic trial graph has exp(3u)=1/(1+m t³). It stays strictly
outside the horizon, has the physical negative momentum sign, and
extends all the way from the anchor to the axis for every finite m≥0.
It is a comparator, not a purported exact extremal solution.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def trialD (m t : ℝ) : ℝ := 1+m*t^3
def trialU (m t : ℝ) : ℝ := -log (trialD m t)/3
def trialP (m t : ℝ) : ℝ := -m*t^2/trialD m t

theorem trialD_pos {m t : ℝ} (hm : 0≤m) (ht : 0≤t) : 0<trialD m t := by
  unfold trialD; linarith [mul_nonneg hm (pow_nonneg ht 3)]

theorem trial_load {m t : ℝ} (hm : 0≤m) (ht : 0≤t) :
    load m t (trialU m t)=m*t^3/trialD m t := by
  unfold load trialU
  rw [show 3*(-log (trialD m t)/3)= -log (trialD m t) by ring,exp_neg,exp_log (trialD_pos hm ht)]
  ring

theorem trial_clearance {m t : ℝ} (hm : 0≤m) (ht : 0≤t) :
    1-load m t (trialU m t)=1/trialD m t := by
  rw [trial_load hm ht]
  field_simp [(trialD_pos hm ht).ne']
  unfold trialD
  ring

theorem trial_exterior {m t : ℝ} (hm : 0≤m) (ht : 0≤t) : load m t (trialU m t)<1 := by
  apply sub_pos.mp
  rw [trial_clearance hm ht]
  exact one_div_pos.mpr (trialD_pos hm ht)

theorem trial_incline {m t : ℝ} (hm : 0≤m) (ht : 0≤t) :
    1+t*trialP m t=1/trialD m t := by
  unfold trialP
  field_simp [(trialD_pos hm ht).ne']; unfold trialD; ring

theorem trial_taper {m t : ℝ} (hm : 0≤m) (ht : 0≤t) :
    taper t (load m t (trialU m t))=(1+m*t^5)/trialD m t := by
  rw [trial_load hm ht]; unfold taper ang
  field_simp [(trialD_pos hm ht).ne']; unfold trialD; ring

theorem trial_sector {m t : ℝ} (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) :
    DiskSector m t (trialU m t) (trialP m t) := by
  refine ⟨trial_exterior hm ht.1.le,?_,?_⟩
  · rw [trial_incline hm ht.1.le]
    exact one_div_pos.mpr (trialD_pos hm ht.1.le)
  · unfold loadRatio
    rw [←mul_div_assoc,le_div_iff₀ (taper_pos ht (trial_exterior hm ht.1.le))]
    have E : trialP m t*taper t (load m t (trialU m t))-(-t*load m t (trialU m t)) =
        -m*t^2*ang t/(trialD m t)^2 := by
      rw [trial_taper hm ht.1.le,trial_load hm ht.1.le]
      unfold trialP ang
      field_simp [(trialD_pos hm ht.1.le).ne']; unfold trialD; ring
    have H := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (sq_nonneg t)) (ang_pos ht).le) (sq_nonneg (trialD m t))
    linarith

theorem trial_tangent {m t : ℝ} (hm : 0≤m) (ht : 0≤t) : HasDerivAt (trialU m) (trialP m t) t := by
  have D := (((hasDerivAt_id' t).fun_pow 3).const_mul m).const_add 1
  apply (((D.log (trialD_pos hm ht).ne').neg).div_const 3).congr_deriv
  unfold trialP trialD
  ring

theorem trial_gram {m t : ℝ} (hm : 0≤m) (ht : 0≤t) :
    gram t (load m t (trialU m t)) (trialP m t) =
      1+ang t*m*t^3*(1+m*t)/(trialD m t)^2 := by
  rw [gram_vacuum_plus (trial_exterior hm ht),trial_incline hm ht,trial_clearance hm ht,trial_load hm ht]
  unfold trialP
  field_simp [(trialD_pos hm ht).ne'] <;> ring

def trialGram (m t : ℝ) : ℝ := 1+ang t*m*t^3*(1+m*t)/(trialD m t)^2

theorem trial_density {m t : ℝ} (hm : 0≤m) (ht : t∈Icc (0:ℝ) 1) :
    excessDensity m (trialU m) (trialP m) t =
      ang t*m*t*(1+m*t)/((trialD m t)^2*(sqrt (trialGram m t)+1)) := by
  rcases eq_or_lt_of_le ht.1 with e|t0
  · subst t; simp [excessDensity]
  · have d := (trialD_pos hm ht.1).ne'
    have A : 0 ≤ ang t := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
    have G : 0 ≤ trialGram m t := by
      unfold trialGram
      exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg A hm)
        (pow_nonneg ht.1 3)) (by nlinarith [mul_nonneg hm ht.1])) (sq_nonneg _))
    have S := sq_sqrt G
    have R : sqrt (trialGram m t)+1≠0 := (by linarith [sqrt_nonneg (trialGram m t)] : 0<sqrt (trialGram m t)+1).ne'
    unfold excessDensity
    rw [show gram t (load m t (trialU m t)) (trialP m t)=trialGram m t from trial_gram hm ht.1]
    apply (div_eq_div_iff (pow_ne_zero 2 t0.ne') (mul_ne_zero (pow_ne_zero 2 d) R)).mpr
    calc
      _ = (trialD m t)^2*((sqrt (trialGram m t))^2-1) := by ring
      _ = _ := by rw [S]; unfold trialGram; field_simp [d] <;> ring

theorem trial_competitor {m : ℝ} (hm : 0≤m) : Competitor m (trialU m) (trialP m) := by
  have d : Continuous (trialD m) := by unfold trialD; fun_prop
  have G : ContinuousOn (trialGram m) (Icc 0 1) := by
    unfold trialGram ang
    fun_prop (disch:=intro t ht; exact pow_ne_zero 2 (trialD_pos hm ht.1).ne')
  refine ⟨by simp [trialU,trialD],fun t ht=>(trial_tangent hm ht.1).continuousAt.continuousWithinAt,
    ?_,fun t ht=>trial_tangent hm ht.1.le,fun t ht=>trial_sector hm ht,?_⟩
  · unfold trialP
    fun_prop (disch:=intro t ht; exact (trialD_pos hm ht.1.le).ne')
  · have S := continuous_sqrt.comp_continuousOn G
    apply ContinuousOn.congr _ (fun t ht=>trial_density hm ht)
    exact (show ContinuousOn (fun t:ℝ=>ang t*m*t*(1+m*t)) (Icc 0 1) by unfold ang; fun_prop).div
      ((d.continuousOn.pow 2).mul (S.add continuousOn_const))
      (fun t ht=>mul_ne_zero (pow_ne_zero 2 (trialD_pos hm ht.1).ne')
        (by linarith [sqrt_nonneg (trialGram m t)]))

theorem exact_trial_upper {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0<m) :
    excessArea m u p ≤ excessArea m (trialU m) (trialP m) :=
  least_area s (trial_competitor hm.le) hm

#print axioms trial_competitor
#print axioms exact_trial_upper
end AdS4CFT3.DiskThermal.BlackBrane
