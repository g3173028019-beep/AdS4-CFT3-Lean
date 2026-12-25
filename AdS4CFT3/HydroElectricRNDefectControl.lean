import AdS4CFT3.HydroSpectralGlobalRNForcedUV

/-!
# A uniform sup-norm estimate for inhomogeneous ingoing current errors

If a trial current is `wY`, its difference from the exact current obeys
a scalar terminal equation. The new coefficient `w/f` is regular at the
horizon. The intrinsic Volterra direction and its contractive kernel
control the residual without dividing by the bulk field at any point.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Hor.RN

def onInterval (h : ℝ → ℂ) (c : ContinuousOn h (Icc (0:ℝ) 1)) : X :=
  ⟨fun u=>h u,continuousOn_iff_continuous_domRestrict.mp c⟩

theorem onInterval_eq (h : ℝ → ℂ) (c : ContinuousOn h (Icc (0:ℝ) 1))
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : DC.lift (onInterval h c) x=h x := by
  change h (DC.clip x:ℝ)=_; rw [DC.clip_val hx]

theorem current_interval {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) :
    ContinuousOn (GlobalRN.current ha hs W) (Icc (0:ℝ) 1) := by
  intro x hx; rcases hx.2.eq_or_lt with e|p
  · subst x
    rw [continuousWithinAt_Icc_iff_Iic zero_lt_one,← continuousWithinAt_Iio_iff_Iic]
    change Tendsto _ _ (𝓝 (GlobalRN.current ha hs W 1)); rw [(unit_at_horizon ha hs W).2]
    exact (actual_wave ha hs W).Jtip
  · exact ((actual_wave ha hs W).dj x ⟨hx.1,p⟩).continuousAt.continuousWithinAt

/-- The sign is fixed by terminal data at the horizon, rather than by a
formal inverse for a differential operator. -/
theorem forced_terminal_current {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (B : X) {E : ℝ → ℂ} (tip : Tendsto E (𝓝[<](1:ℝ)) (𝓝 0))
    (ed : ∀x∈Ico (0:ℝ) 1, HasDerivAt E (2*s/(Planar.f a x:ℂ)*E x+DC.lift B x) x)
    {u : ℝ} (hu : u∈Ico (0:ℝ) 1) : E u= -Kernel.flux a s B u := by
  have l:Tendsto (fun x=>E x+Kernel.flux a s B x) (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [add_zero] using tip.add (terminal_flux ha hs B)
  have d (x:ℝ) (h:x∈Ico (0:ℝ) 1) : HasDerivAt (fun v=>E v+Kernel.flux a s B v)
      (2*s/(Planar.f a x:ℂ)*(E x+Kernel.flux a s B x)) x := by
    apply ((ed x h).fun_add (Kernel.fluxD ha hs B h)).congr_deriv; ring
  exact eq_neg_of_add_eq_zero_left (no_terminal_homogeneous ha hs l d hu)

/-- A residual of size H gives a uniform error of at most 4H. No
positivity of Y, true current, or complex trial is assumed. -/
theorem stable_terminal_error {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    {E R g Y : ℝ → ℂ} (ec : ContinuousOn E (Icc (0:ℝ) 1))
    (rc : ContinuousOn R (Icc (0:ℝ) 1)) (gc : ContinuousOn g (Icc (0:ℝ) 1))
    (yc : ContinuousOn Y (Icc (0:ℝ) 1)) (ez : E 1=0)
    (ed : ∀x∈Ico (0:ℝ) 1,
      HasDerivAt E (2*s/(Planar.f a x:ℂ)*E x+(R x*Y x-g x*E x)) x)
    {H : ℝ} (hp : 0≤H) (rb : ∀x∈Icc (0:ℝ) 1, ‖R x‖≤H)
    (gb : ∀x∈Icc (0:ℝ) 1, ‖g x‖≤1/2) (yb : ∀x∈Icc (0:ℝ) 1, ‖Y x‖≤2)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : ‖E u‖≤4*H := by
  let T:=onInterval E ec
  let side:=fun x:ℝ=>R x*Y x-g x*E x
  have sc:ContinuousOn side (Icc (0:ℝ) 1) := (rc.mul yc).sub (gc.mul ec)
  let B:=onInterval side sc
  have bc (x:ℝ) (h:x∈Icc (0:ℝ) 1) : DC.lift B x=side x := onInterval_eq side sc h
  have cap (x:ℝ) (h:x∈Icc (0:ℝ) 1) : ‖E x‖≤‖T‖ := by
    rw [←onInterval_eq E ec h]; exact DC.lift_bound ..
  have z:Tendsto E (𝓝[<](1:ℝ)) (𝓝 0) := by
    have hc:=ec (x:=1) (by norm_num)
    rw [continuousWithinAt_Icc_iff_Iic zero_lt_one,← continuousWithinAt_Iio_iff_Iic] at hc
    simpa only [ContinuousWithinAt,ez] using hc
  have eq (x:ℝ) (h:x∈Ico (0:ℝ) 1) : E x= -Kernel.flux a s B x := by
    apply forced_terminal_current ha hs B z _ h
    intro y hy; rw [bc y ⟨hy.1,hy.2.le⟩]; exact ed y hy
  let L:=H*2+(1/2)*‖T‖
  have lp:0≤L := by unfold L; positivity
  have small:‖T‖≤L := by
    apply (ContinuousMap.norm_le T lp).mpr
    intro x; change ‖E (x:ℝ)‖≤L
    rcases x.property.2.eq_or_lt with e|p
    · rw [e,ez,norm_zero]; exact lp
    · rw [eq _ ⟨x.property.1,p⟩,norm_neg]
      apply (suffix_flux ha hs B ⟨x.property.1,p⟩ lp _).trans
      · exact mul_le_of_le_one_right lp (sub_le_self _ x.property.1)
      · intro y hy
        have h:Icc (x:ℝ) 1⊆Icc (0:ℝ) 1 := Icc_subset_Icc_left x.property.1
        rw [bc y (h hy)]; unfold side
        have a:‖R y*Y y‖≤H*2 := (norm_mul _ _).le.trans (mul_le_mul (rb _ (h hy)) (yb _ (h hy)) (norm_nonneg _) hp)
        have b:‖g y*E y‖≤(1/2)*‖T‖ := (norm_mul _ _).le.trans (mul_le_mul (gb _ (h hy)) (cap _ (h hy)) (norm_nonneg _) (by norm_num))
        exact (norm_sub_le (R y*Y y) (g y*E y)).trans (add_le_add a b)
  exact (cap u hu).trans (by dsimp only [L] at small; linarith)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
