import AdS4CFT3.HydroElectricRNSecondSignedMoment

/-!
# Double spectral sign change in both moment-null charge/stress detectors

At fixed bias, the integrated quadrature has two null directions. They
are not optically invisible: the second moment and the positive radial
UV tail force an ordered gain/loss/gain band pattern separately for
each. The two directions are fully calibrated from equilibrium data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand ElectricJet

theorem null_detector_two_crossings {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b)
    (kn : K≠0) {u : Source} (un : u≠0) (null : measuredArea β α b K u u=0) :
    Moment.Alternation (difference β α b K u u) := by
  have E:=finite_bias_second_sum bp ap (ap.trans lt) kn u u
  unfold measuredArea at null; rw [null,mul_zero] at E
  obtain ⟨Ω,p,H⟩:=high_frequency_gain bp ap lt kn un
  apply Moment.two_moment_alternation (continuous_difference bp ap (ap.trans lt) kn u u) (difference_even β α b K u u)
    (by simp [difference]) (difference_sum bp ap (ap.trans lt) kn u u).1 (finite_bias_second_integrable bp ap (ap.trans lt) kn u u) null E p H

theorem calibrated_null_crossings {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let u:=mixedDetector (nullSlope β α b)
    Moment.Alternation (difference β α b K electricSource electricSource) ∧ Moment.Alternation (difference β α b K u u) := by
  refine ⟨pure_current_two_crossings bp ap lt kn,null_detector_two_crossings bp ap lt kn ?_ ?_⟩
  · intro h; have q:=congrArg Prod.fst h; norm_num [mixedDetector] at q
  · simpa using tuned_detector_sum bp ap lt kn 0

theorem positive_below_scale {F:ℝ→ℝ} {h:ℝ} (cont:Continuous F) (i:Integrable F)
    (j:Integrable (fun x:ℝ=>x^2*F x)) (mean:(∫x:ℝ,x^2*F x)=h*(∫x:ℝ,F x))
    (ev:∀x,F (-x)=F x) (z:F 0=0) (gain:∀x,0≤F x) {r:ℝ} (high:∀x,r≤x→0<F x) :
    ∃ω:ℝ,0<ω ∧ ω^2<h ∧ 0<F ω := by
  let G:=fun x:ℝ=>(x^2-h)*F x
  have gc:Continuous G := ((continuous_id.pow 2).sub continuous_const).mul cont
  have eq:G=(fun x:ℝ=>x^2*F x-h*F x) := by funext x;dsimp [G];ring
  have gi:Integrable G := eq ▸ j.sub (i.const_mul h)
  have zero:(∫x:ℝ,G x)=0 := by rw [eq,integral_sub j (i.const_mul h),integral_const_mul,mean,sub_self]
  obtain ⟨x,xp⟩:∃x:ℝ,G x<0 := by
    by_contra! nn
    have ae:G=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) gi).mp zero
    have ident:G=0 := (gc.ae_eq_iff_eq volume continuous_const).mp ae
    let y:=1+max r (|h|+1)
    have yr:r≤y := by unfold y;linarith only [le_max_left r (|h|+1)]
    have big:h<y^2 := by
      have yy:|h|+1≤y := by unfold y;linarith only [le_max_right r (|h|+1)]
      nlinarith only [sq_nonneg (y-1),le_abs_self h,abs_nonneg h,yy]
    exact (mul_pos (sub_pos.mpr big) (high y yr)).ne' (congrFun ident y)
  have f:0<F x := lt_of_le_of_ne (gain x) (fun e=>by unfold G at xp;rw [←e,mul_zero] at xp;exact (lt_irrefl _ xp))
  have lo:x^2<h := sub_neg.mp (neg_of_mul_neg_left xp f.le)
  have same:F |x|=F x := by
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p];exact ev x
  refine ⟨|x|,abs_pos.mpr ?_,(sq_abs x).trans_lt lo,same ▸ f⟩
  rintro rfl;exact (ne_of_gt f) z

/-- If a source gains at every frequency, its gain must extend below
the scale set by the second moment. No universal crossing location or
common crossing for distinct source directions follows. -/
theorem gain_below_moment_scale {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b)
    (kn : K≠0) {u : Source} (un : u≠0) (gain : ∀ω,0≤difference β α b K u u ω) :
    ∃ω:ℝ,0<ω ∧ ω^2<3*K^2/4 ∧ 0<difference β α b K u u ω := by
  obtain ⟨r,_,high⟩:=high_frequency_gain bp ap lt kn un
  exact positive_below_scale (continuous_difference bp ap (ap.trans lt) kn u u)
    (difference_sum bp ap (ap.trans lt) kn u u).1 (finite_bias_second_integrable bp ap (ap.trans lt) kn u u)
    (finite_bias_second_sum bp ap (ap.trans lt) kn u u) (difference_even β α b K u u) (by simp [difference]) gain high

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
