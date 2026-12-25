import AdS4CFT3.HydroNonlinearRNFrequencyCrossing

/-!
# All-momentum positive and negative absorption changes under finite bias

For two distinct positive biases at the same temperature, the change
of the *integrated*, unsubtracted absorption matrix has strictly
negative determinant at every nonzero physical K. Two independently
programmable stress/current polarizations are calibrated to see equal
and opposite signed areas. Each sees its assigned sign on an actual
open positive-frequency band. This all-K statement does not assume a
separate pure-current crossing on every wave number.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def pressureShift (β α b : ℝ) := (reducedMassieu b-reducedMassieu α)/β^3
def densityShift (β α b : ℝ) := (charge1 b-charge1 α)/β^2
def momentScale (β K : ℝ) := Real.pi*(1/β)*K^2
def mixedDetector (d : ℝ) : Source := (1,d)
def nullSlope (β α b : ℝ) := -3*pressureShift β α b/(2*densityShift β α b)
def measuredArea (β α b K : ℝ) (u v : Source) := ∫ω:ℝ,difference β α b K u v ω

theorem density_shift_positive {β α b : ℝ} (bp : 0<β) (lt : α<b) : 0<densityShift β α b := by
  have c:StrictMono charge1 := strictMono_of_deriv_pos (fun x=>by rw [(charge_second x).deriv]; exact (charge_signs x).1)
  exact div_pos (sub_pos.mpr (c lt)) (sq_pos_of_pos bp)

theorem finite_bias_matrix {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) (u v : Source) :
    measuredArea β α b K u v=momentScale β K*
      (3*pressureShift β α b*u.1*v.1+densityShift β α b*(u.1*v.2+u.2*v.1)) := by
  have e:=(difference_sum bp ap (ap.trans lt) kn u v).2
  unfold measuredArea momentScale pressureShift densityShift; rw [e]; ring

/-- The area matrix can never be positive or negative semidefinite. -/
theorem finite_bias_determinant {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let A:=measuredArea β α b K
    A metric metric*A electricSource electricSource-(A metric electricSource)^2=
      -(momentScale β K*densityShift β α b)^2 ∧ -(momentScale β K*densityShift β α b)^2<0 := by
  dsimp only; have E:=finite_bias_matrix bp ap lt kn
  have mp:0<momentScale β K := by unfold momentScale; exact mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  refine ⟨?_,neg_neg_of_pos (sq_pos_of_pos (mul_pos mp (density_shift_positive bp lt)))⟩
  rw [E,E,E]; simp [metric,electricSource]

theorem tuned_detector_sum {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) (d : ℝ) :
    let u:=mixedDetector (nullSlope β α b+d)
    measuredArea β α b K u u=2*momentScale β K*densityShift β α b*d := by
  dsimp only; rw [finite_bias_matrix bp ap lt kn]
  unfold mixedDetector nullSlope; dsimp
  field_simp [(density_shift_positive bp lt).ne']; ring

theorem continuous_difference {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bpos : 0<b) (kn : K≠0) (u v : Source) :
    Continuous (difference β α b K u v) :=
  continuous_id.mul ((optical_continuity bp bpos kn u v).sub (optical_continuity bp ap kn u v))

theorem area_positive_band {f : ℝ → ℝ} (C : Continuous f) (e : ∀x,f (-x)=f x) (z : f 0=0)
    (positive : 0<∫x:ℝ,f x) : ∃a b:ℝ,0<a ∧ a<b ∧ ∀x∈Ioo a b,0<f x := by
  have exists_pos:∃x,0<f x := by
    by_contra! all; exact (not_lt.mpr (integral_nonpos all)) positive
  obtain ⟨x,p,h⟩:=positive_witness e z exists_pos
  have near: {y:ℝ | 0<y ∧ 0<f y}∈𝓝 x := by
    filter_upwards [eventually_gt_nhds p,C.continuousAt.tendsto.eventually_const_lt h] with y a b using ⟨a,b⟩
  obtain ⟨l,r,m,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp near
  exact ⟨x,r,p,m.2,fun y n=>(sub ⟨m.1.trans n.1,n.2⟩).2⟩

theorem negative_factor {a b : ℝ} (ap : 0<a) (h : a*b<0) : b<0 := by
  by_contra! n; exact (not_lt.mpr (mul_nonneg ap.le n)) h

/-- Bounds concern the measured retarded absorption itself (positive
frequency removes the external omega factor). No ordering of the two
witness bands, or disjointness between the two detectors, is required. -/
theorem opposite_polarized_bands {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let U:=mixedDetector (nullSlope β α b+1); let V:=mixedDetector (nullSlope β α b-1)
    (∃l h:ℝ,0<l ∧ l<h ∧ ∀ω∈Ioo l h,(forceSpectrum β α K U U ω).im<(forceSpectrum β b K U U ω).im) ∧
    (∃l h:ℝ,0<l ∧ l<h ∧ ∀ω∈Ioo l h,(forceSpectrum β b K V V ω).im<(forceSpectrum β α K V V ω).im) := by
  let U:=mixedDetector (nullSlope β α b+1); let V:=mixedDetector (nullSlope β α b-1)
  have mp:0<momentScale β K := by unfold momentScale; exact mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have np:=density_shift_positive bp lt
  have F:=tuned_detector_sum bp ap lt kn 1
  have G:=tuned_detector_sum bp ap lt kn (-1)
  have a:0<∫ω:ℝ,difference β α b K U U ω := by change 0<measuredArea _ _ _ _ _ _; rw [F]; positivity
  have d:0<∫ω:ℝ,-difference β α b K V V ω := by
    rw [integral_neg]; change 0< -measuredArea _ _ _ _ _ _
    change measuredArea β α b K V V=_ at G; rw [G]; simp; positivity
  obtain ⟨l,h,lp,lh,A⟩:=area_positive_band (continuous_difference bp ap (ap.trans lt) kn U U)
    (difference_even β α b K U U) (by simp [difference]) a
  obtain ⟨L,H,Lp,LH,B⟩:=area_positive_band (continuous_difference bp ap (ap.trans lt) kn V V).neg
    (fun y=>by simp [difference_even]) (by simp [difference]) d
  refine ⟨⟨l,h,lp,lh,?_⟩,⟨L,H,Lp,LH,?_⟩⟩
  · intro ω m; exact sub_pos.mp ((mul_pos_iff_of_pos_left (lp.trans m.1)).mp (A ω m))
  · intro ω m; exact sub_neg.mp (negative_factor (Lp.trans m.1) (neg_pos.mp (B ω m)))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
