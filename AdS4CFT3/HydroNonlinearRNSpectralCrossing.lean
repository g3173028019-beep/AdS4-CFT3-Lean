import AdS4CFT3.HydroNonlinearRNStaticContrast

/-!
# Increasing chemical bias must redistribute optical charge absorption

At sufficiently small but nonzero physical momentum an increase of
positive chemical bias strictly increases the inverse-frequency static
moment. At the same time the *unsubtracted difference* of the ordinary
first moments vanishes exactly. The genuine current absorption curves
therefore differ with both signs, at strictly positive frequencies.
The result is not a fitted crossing of two hydrodynamic pole models.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

theorem neither_sign {F : ℝ → ℝ} (I : Integrable F) (mass : (∫ω:ℝ,F ω)=0)
    (different : ¬F=ᵐ[volume] 0) : (¬(0≤ᵐ[volume] F)) ∧ (¬(F≤ᵐ[volume] 0)) := by
  constructor
  · intro pos; exact different ((integral_eq_zero_iff_of_nonneg_ae pos I).mp mass)
  · intro neg
    have p:0≤ᵐ[volume] (-F) := by
      filter_upwards [neg] with t ht using neg_nonneg.mpr ht
    have n:(∫ω:ℝ,(-F) ω)=0 := by simp [integral_neg,mass]
    have ev: -F=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae p I.neg).mp n
    apply different; filter_upwards [ev] with t h
    change -(F t)=0 at h; simpa using h

theorem difference_even (β α α' K : ℝ) (u v : Source) (ω : ℝ) :
    difference β α α' K u v (-ω)=difference β α α' K u v ω := by
  have sym (a : ℝ) : (forceSpectrum β a K u v (-ω)).im= -(forceSpectrum β a K u v ω).im := by
    unfold forceSpectrum; rw [axis_units,axis_units,neg_div,(real_even_imag_odd ..).2]; ring
  unfold difference; rw [sym,sym]; ring

theorem static_gap_forces_changes {β α α' K : ℝ} (bp : 0<β) (ap : 0<α) (a'p : 0<α') (kn : K≠0)
    (gap : staticReading (forceSpectrum β α K) electricSource electricSource<
      staticReading (forceSpectrum β α' K) electricSource electricSource) :
    (¬(0≤ᵐ[volume] difference β α α' K electricSource electricSource)) ∧
      (¬(difference β α α' K electricSource electricSource≤ᵐ[volume] 0)) := by
  obtain ⟨I,z⟩:=current_redistribution bp ap a'p kn
  refine neither_sign I z ?_
  intro same
  have e: inverseDensity (forceSpectrum β α K) electricSource electricSource=ᵐ[volume]
      inverseDensity (forceSpectrum β α' K) electricSource electricSource := by
    filter_upwards [same,volume.ae_ne (0:ℝ)] with ω h hn
    change ω*((forceSpectrum β α' K electricSource electricSource ω).im-
      (forceSpectrum β α K electricSource electricSource ω).im)=0 at h
    have s:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
    unfold inverseDensity; rw [s]
  exact gap.ne (integral_congr_ae e)

theorem positive_witness {F : ℝ → ℝ} (even : ∀ω,F (-ω)=F ω) (zero : F 0=0)
    (h : ∃ω,0<F ω) : ∃ω,0<ω ∧ 0<F ω := by
  obtain ⟨ω,h⟩:=h
  rcases lt_trichotomy ω 0 with n|z|p
  · exact ⟨-ω,neg_pos.mpr n,by simpa only [even] using h⟩
  · subst ω; rw [zero] at h; exact (lt_irrefl _ h).elim
  · exact ⟨ω,p,h⟩

/-- Distinct gains and losses of the true *positive-frequency*
absorption are forced; the claim excludes the vacuous zero-frequency
crossing of odd retarded spectra. -/
theorem observed_opposite_changes {β α α' : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<α')
    {K : ℕ → ℝ} (kp : ∀n,0<K n) (kz : Tendsto K atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∃x y:ℝ,0<x ∧ 0<y ∧
      (forceSpectrum β α (K n) electricSource electricSource x).im<
        (forceSpectrum β α' (K n) electricSource electricSource x).im ∧
      (forceSpectrum β α' (K n) electricSource electricSource y).im<
        (forceSpectrum β α (K n) electricSource electricSource y).im := by
  filter_upwards [electric_static_gap bp ap lt kp kz] with n gap
  let F:=difference β α α' (K n) electricSource electricSource
  obtain ⟨p,m⟩:=static_gap_forces_changes bp ap (ap.trans lt) (kp n).ne' gap
  have ep : ∃x,0<F x := by
    by_contra! h; exact m (ae_of_all _ h)
  have em : ∃x,0< -F x := by
    by_contra! h; exact p (ae_of_all _ (fun x=>neg_nonpos.mp (h x)))
  have e:∀x,F (-x)=F x := fun x=>difference_even β α α' (K n) electricSource electricSource x 
  have z:F 0=0 := by simp [F,difference]
  obtain ⟨x,xp,xh⟩:=positive_witness e z ep
  obtain ⟨y,yp,yh⟩:=positive_witness (F:=fun t=> -F t) (fun t=>by rw [e]) (by simp [z]) em
  change 0<x*(_-_) at xh; change 0< -(y*(_-_)) at yh
  have hxy:0<y* ((forceSpectrum β α (K n) electricSource electricSource y).im-
      (forceSpectrum β α' (K n) electricSource electricSource y).im) := by linarith
  exact ⟨x,y,xp,yp,sub_pos.mp ((mul_pos_iff_of_pos_left xp).mp xh),
    sub_pos.mp ((mul_pos_iff_of_pos_left yp).mp hxy)⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
