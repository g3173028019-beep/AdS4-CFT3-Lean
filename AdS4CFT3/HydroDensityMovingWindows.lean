import AdS4CFT3.HydroDensityStaticDispersion

/-!
# Integrated spectral peaks in shrinking physical-frequency windows

Choose half-width q²T with T→∞ and 2qT<c eventually: each side window
resolves a single mode, yet contains unboundedly many intrinsic linewidths.
This proves a *measured* peak-area limit, instead of integrating a
pointwise limiting formula by fiat. Uniform domination of the resolved
spectra is neither assumed nor required.
-/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ENNReal Interval
namespace AdS4CFT3.Planar.Hydro.Spectral

namespace Windows

def peak (Ω : ℝ) (S : ℝ → ℝ → ℝ) (q s T : ℝ) :=
  ∫ ω in window q s T, cut Ω S q ω

def truncPull (F : ℝ → ℝ) (q s T : ℝ) : ℝ → ℝ :=
  (Ioc (-T) T).indicator (pull F q s)

theorem trunc_integrable {F : ℝ → ℝ} (I : Integrable F) {q : ℝ}
    (qn : q≠0) (s T : ℝ) : Integrable (truncPull F q s T) :=
  (pull_integrable I qn s).indicator measurableSet_Ioc

theorem trunc_nonnegative {F : ℝ → ℝ} (P : ∀ ω, 0≤F ω)
    (q s T u : ℝ) : 0 ≤ truncPull F q s T u := by
  by_cases m : u∈Ioc (-T) T
  · simpa only [truncPull,indicator_of_mem m,pull] using
      mul_nonneg (sq_nonneg q) (P (chart q s u))
  · simp [truncPull,m]

theorem truncIntegral (F : ℝ → ℝ) (q s : ℝ) {T : ℝ} (tp : 0 ≤ T) :
    (∫ u, truncPull F q s T u) = ∫ ω in window q s T, F ω := by
  rw [truncPull,integral_indicator measurableSet_Ioc]
  exact detuning_jacobian F q s T tp

/-- Fatou on expanding detuning windows gives an individual area
lower bound. The integral on the right uses the *original* frequency
and its correct Jacobian. -/
theorem single_liminf {F : ℕ → ℝ → ℝ} {q T : ℕ → ℝ} {p : ℝ → ℝ} {s : ℝ}
    (qp : ∀ n, 0<q n) (tp : ∀ n, 0≤T n) (gi : Tendsto T atTop atTop)
    (fi : ∀ n, Integrable (F n)) (fn : ∀ n ω, 0≤F n ω) (pi : Integrable p)
    (pn : ∀ ω, 0≤p ω)
    (rays : ∀ᵐ u : ℝ, Tendsto (fun n => pull (F n) (q n) s u) atTop (𝓝 (p u))) :
    ENNReal.ofReal (∫ u, p u) ≤
      liminf (fun n => ENNReal.ofReal (∫ ω in window (q n) s (T n), F n ω)) atTop := by
  let G := fun n => truncPull (F n) (q n) s (T n)
  have ig (n : ℕ) : Integrable (G n) := trunc_integrable (fi n) (qp n).ne' _ _
  have ng (n : ℕ) (u : ℝ) : 0≤G n u := trunc_nonnegative (fn n) _ _ _ _
  have limits : ∀ᵐ u : ℝ, Tendsto (fun n => G n u) atTop (𝓝 (p u)) := by
    filter_upwards [rays] with u hu
    apply hu.congr'
    filter_upwards [gi.eventually (eventually_gt_atTop |u|)] with n hi
    have m : u ∈ Ioc (-(T n)) (T n) := ⟨by linarith [neg_abs_le u],(le_abs_self u).trans hi.le⟩
    simp [G,truncPull,m]
  have f : ENNReal.ofReal (∫ u, p u) ≤
      liminf (fun n => ENNReal.ofReal (∫ u, G n u)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal pi (ae_of_all _ pn)]
    simp_rw [ofReal_integral_eq_lintegral_ofReal (ig _) (ae_of_all _ (ng _))]
    calc
      _ = ∫⁻ u, liminf (fun n => ENNReal.ofReal (G n u)) atTop :=
        lintegral_congr_ae (limits.mono fun u hu =>
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n => (ig n).aemeasurable.ennreal_ofReal)
  simpa only [G,truncIntegral _ _ _ (tp _)] using f

/-- Disjointness, rather than any spectral ansatz, prevents double
counting when allocating the independently measured static budget. -/
theorem sum_peaks_le {Ω q c T : ℝ} {S : ℝ → ℝ → ℝ}
    (is : IntegrableOn (S q) (band Ω)) (ns : ∀ ω, 0≤S q ω)
    (qp : 0<q) (cp : 0<c) (sm : 2*q*T < c) :
    peak Ω S q (-c) T + peak Ω S q 0 T + peak Ω S q c T ≤ irWeight Ω S q := by
  obtain ⟨ab,ac,bc⟩ := separated qp cp sm
  have f := cut_integrable.mpr is
  have fn (ω : ℝ) : 0≤cut Ω S q ω := indicator_nonneg (fun ω _ => ns ω) ω
  have m : MeasurableSet (window q 0 T) := measurableSet_Ioc
  have r : MeasurableSet (window q c T) := measurableSet_Ioc
  unfold peak
  rw [←setIntegral_union ab m f.integrableOn f.integrableOn,
    ←setIntegral_union (disjoint_union_left.mpr ⟨ac,bc⟩) r f.integrableOn f.integrableOn,
    ←integral_cut]
  exact setIntegral_le_integral f (ae_of_all _ fn)

/-- One-sided control sufficient to squeeze a measured nonnegative
integral. Negative thresholds are automatic. -/
def lower (x : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ m<a, ∀ᶠ n in atTop, m<x n

theorem lower_from_liminf {x : ℕ → ℝ} {a : ℝ} (xn : ∀ n, 0≤x n)
    (lo : ENNReal.ofReal a ≤ liminf (fun n => ENNReal.ofReal (x n)) atTop) :
    lower x a := by
  intro m lt
  by_cases mp : 0≤m
  · have lt' := (ENNReal.ofReal_lt_ofReal_iff (mp.trans_lt lt)).mpr lt
    filter_upwards [eventually_lt_of_lt_liminf (lt'.trans_le lo)] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
  · exact Eventually.of_forall fun n => (lt_of_not_ge mp).trans_le (xn n)

/-- Three disjoint contributions saturating one finite positive budget
must each saturate their own sharp lower bound. The three masses need
not be equal, and the budget need only converge. -/
theorem allocation {x y z U : ℕ → ℝ} {a b c : ℝ} (lx : lower x a) (ly : lower y b)
    (lz : lower z c) (up : ∀ᶠ n in atTop, x n+y n+z n≤U n)
    (full : Tendsto U atTop (𝓝 (a+b+c))) :
    Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 b) ∧ Tendsto z atTop (𝓝 c) := by
  have joint (ε : ℝ) (ep : 0<ε) :
      ∀ᶠ n in atTop, dist (x n) a < ε ∧ dist (y n) b < ε ∧ dist (z n) c < ε := by
    have xu := lx (a-ε/4) (by linarith)
    have yu := ly (b-ε/4) (by linarith)
    have zu := lz (c-ε/4) (by linarith)
    have fu := full.eventually (Iio_mem_nhds (show a+b+c<a+b+c+ε/4 by linarith))
    filter_upwards [xu,yu,zu,up,fu] with n x₁ y₁ z₁ u₁ u₂
    change U n<a+b+c+ε/4 at u₂
    simp only [Real.dist_eq,abs_lt]
    constructor
    · constructor <;> linarith
    constructor <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr (fun ε ep => (joint ε ep).mono fun _ h => h.1),
    Metric.tendsto_nhds.mpr (fun ε ep => (joint ε ep).mono fun _ h => h.2.1),
    Metric.tendsto_nhds.mpr (fun ε ep => (joint ε ep).mono fun _ h => h.2.2)⟩

/-- If the experimental bandwidth is fixed and contains the origins
of the three shrinking windows, its clipping becomes an exact identity
on those windows. The output can then be reported as a bare set integral. -/
theorem eventually_unclipped {Ω c : ℝ} (Ωp : 0<Ω) {q T : ℕ → ℝ}
    (qz : Tendsto q atTop (𝓝 0))
    (narrow : Tendsto (fun n => q n*T n) atTop (𝓝 0))
    (S : ℝ → ℝ → ℝ) :
    ∀ᶠ n in atTop, peak Ω S (q n) c (T n) =
      ∫ ω in window (q n) c (T n), S (q n) ω := by
  have wid : Tendsto (fun n => (q n)^2*T n) atTop (𝓝 0) := by
    have t := qz.mul narrow
    simpa only [mul_zero,pow_two,mul_assoc] using t
  have mid := qz.mul_const c
  rw [zero_mul] at mid
  have l := (mid.sub wid).eventually (Ioi_mem_nhds (show -Ω<0-0 by linarith))
  have r := (mid.add wid).eventually (Iio_mem_nhds (show 0+0<Ω by linarith))
  filter_upwards [l,r] with n hl hr
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ω hω
  have hm : ω∈band Ω := ⟨hl.trans hω.1,hω.2.trans_lt hr⟩
  exact indicator_of_mem hm _

end Windows
end AdS4CFT3.Planar.Hydro.Spectral
