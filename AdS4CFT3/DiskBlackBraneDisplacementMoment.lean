import AdS4CFT3.DiskBlackBraneBulkStiffness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp one-dimensional displacement moment inequality

If 0≤η≤1, its first absolute moment about any h is at least one quarter
of its total mass squared. No smoothness, connectedness, graph, or
symmetry of η is required. The constant is sharp for an interval centered
at h. This localized rearrangement supplies quadratic symmetric-difference
stability for the thermal RT disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def momentTent (h e z : ℝ) := max (e-|z-h|) 0

theorem momentTent_cont (h e : ℝ) : Continuous (momentTent h e) := by
  unfold momentTent; fun_prop

theorem momentTent_outside {h e z : ℝ} (n : z∉Ioc (h-e) (h+e)) : momentTent h e z=0 := by
  apply max_eq_right
  rcases le_or_gt z (h-e) with l|g
  · linarith only [l,neg_le_abs (z-h)]
  · have a : h+e<z := lt_of_not_ge (fun k=>n ⟨g,k⟩)
    linarith only [a,le_abs_self (z-h)]

theorem momentTent_integrable (h e : ℝ) : Integrable (momentTent h e) := by
  apply (momentTent_cont h e).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=h-e) (b:=h+e))
  intro x hx
  by_contra n; exact hx (momentTent_outside (fun q=>n (Ioc_subset_Icc_self q)))

theorem momentTent_area (h : ℝ) {e : ℝ} (ep : 0≤e) : (∫z,momentTent h e z)=e^2 := by
  let a := h-e; let b := h+e
  have ah : a≤h := sub_le_self _ ep
  have hb : h≤b := le_add_of_nonneg_right ep
  have I := (momentTent_cont h e).intervalIntegrable (μ:=volume) a h
  have J := (momentTent_cont h e).intervalIntegrable (μ:=volume) h b
  have V : (∫z,momentTent h e z)=(∫z in a..b,momentTent h e z) := by
    rw [intervalIntegral.integral_of_le (ah.trans hb)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x n=>momentTent_outside (h:=h) (e:=e) n)).symm
  have X : (∫z in a..h,momentTent h e z)=∫z in a..h,(z-a) := by
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le ah] at hz
    unfold momentTent; rw [abs_of_nonpos (sub_nonpos.mpr hz.2),max_eq_left (by dsimp [a] at hz; linarith [hz.1])]
    dsimp [a]; ring
  have Y : (∫z in h..b,momentTent h e z)=∫z in h..b,(b-z) := by
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le hb] at hz
    unfold momentTent; rw [abs_of_nonneg (sub_nonneg.mpr hz.1),max_eq_left (by dsimp [b] at hz; linarith [hz.2])]
    dsimp [b]; ring
  rw [V,←intervalIntegral.integral_add_adjacent_intervals I J,X,Y,
    intervalIntegral.integral_sub (f:=fun z:ℝ=>z) (g:=fun _=>a) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (f:=fun _=>b) (g:=fun z:ℝ=>z) intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const,smul_eq_mul,id_eq,integral_id]
  dsimp [a,b]; ring

theorem momentTent_cutoff_le {a b : ℝ} (ab : a≤b) (h : ℝ) {e : ℝ} (ep : 0≤e) :
    (∫z in a..b,momentTent h e z)≤e^2 := by
  rw [intervalIntegral.integral_of_le ab,←momentTent_area h ep]
  exact setIntegral_le_integral (momentTent_integrable h e) (Eventually.of_forall (fun _=>le_max_right _ _))

theorem bounded_occupation_moment {a b h : ℝ} (ab : a≤b) {η : ℝ→ℝ}
    (bound : ∀z∈Icc a b,η z∈Icc 0 1) (mass : IntervalIntegrable η volume a b)
    (moment : IntervalIntegrable (fun z=>η z*|z-h|) volume a b) :
    (∫z in a..b,η z)^2/4≤∫z in a..b,η z*|z-h| := by
  let m := ∫z in a..b,η z
  let e := m/2
  have mp : 0≤m := intervalIntegral.integral_nonneg ab (fun z hz=>(bound z hz).1)
  have ep : 0≤e := div_nonneg mp (by norm_num)
  have C := (momentTent_cont h e).intervalIntegrable (μ:=volume) a b
  have Q := intervalIntegral.integral_mono_on ab ((mass.const_mul e).sub C) moment (fun z hz=>by
    change e*η z-momentTent h e z≤η z*|z-h|
    have B := bound z hz
    rcases le_or_gt e |z-h| with s|s
    · have W := mul_le_mul_of_nonneg_right s B.1
      linarith only [W,show 0≤momentTent h e z from le_max_right _ _]
    · have W := mul_le_mul_of_nonneg_right B.2 (sub_nonneg.mpr s.le)
      have G : e-|z-h|≤momentTent h e z := le_max_left _ _
      nlinarith only [W,G])
  change (∫z in a..b,e*η z-momentTent h e z)≤_ at Q
  rw [intervalIntegral.integral_sub (mass.const_mul e) C,intervalIntegral.integral_const_mul] at Q
  have M := momentTent_cutoff_le ab h ep
  change e*m-_≤_ at Q
  dsimp [e] at Q M
  change m^2/4≤_
  nlinarith only [Q,M]

#print axioms bounded_occupation_moment
end AdS4CFT3.DiskThermal.BlackBrane
