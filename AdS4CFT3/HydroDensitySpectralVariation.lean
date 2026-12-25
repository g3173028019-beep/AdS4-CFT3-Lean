import AdS4CFT3.HydroDensityMeasuredPeakAreas

/-!
# Total-variation convergence on each resolved hydrodynamic branch

Convergence of the three masses rules out narrower, wandering spikes of
finite integrated weight. We prove the stronger L¹ convergence of each
isolated rescaled density via the common part min(Fₙ,P), dominated by
the *limiting* Lorentzian P. The measured Fₙ need not admit any common
integrable upper bound. As a result even moving detuning bins converge
in absolute weight uniformly over their shapes.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology Interval ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral
namespace Variation

/-- Scheffé's argument for nonnormalised positive densities. It applies
as well to an absent branch with zero limiting mass. -/
theorem density_L1 {F : ℕ → ℝ → ℝ} {P : ℝ → ℝ} (fi : ∀ n, Integrable (F n))
    (pi : Integrable P) (fn : ∀ n u, 0≤F n u) (pn : ∀ u, 0≤P u)
    (pt : ∀ᵐ u : ℝ, Tendsto (fun n => F n u) atTop (𝓝 (P u)))
    (mass : Tendsto (fun n => ∫ u, F n u) atTop (𝓝 (∫ u, P u))) :
    Tendsto (fun n => ∫ u, |F n u-P u|) atTop (𝓝 0) := by
  let G := fun n u => min (F n u) (P u)
  have meas (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    ((fi n).aemeasurable.min pi.aemeasurable).aestronglyMeasurable
  have bound (n : ℕ) : ∀ᵐ u : ℝ, ‖G n u‖ ≤ P u := by
    refine ae_of_all _ (fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (fn n u) (pn u))]
    exact min_le_right _ _
  have ig (n : ℕ) : Integrable (G n) := pi.mono' (meas n) (bound n)
  have gt : ∀ᵐ u : ℝ, Tendsto (fun n => G n u) atTop (𝓝 (P u)) :=
    pt.mono (fun u hu => by simpa only [min_self] using hu.min (tendsto_const_nhds (x:=P u)))
  have m := tendsto_integral_of_dominated_convergence P meas pi bound gt
  have l := (mass.add (tendsto_const_nhds (x:=∫ u, P u))).sub (m.const_mul 2)
  rw [show (∫ u, P u)+(∫ u, P u)-2*(∫ u, P u)=0 by ring] at l
  apply l.congr
  intro n
  have iden : (fun u => |F n u-P u|) = fun u => F n u+P u-2*G n u := by
    funext u
    rcases le_total (F n u) (P u) with a|a
    · rw [abs_of_nonpos (sub_nonpos.mpr a),show G n u=F n u from min_eq_left a]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr a),show G n u=P u from min_eq_right a]; ring
  have i₁ : Integrable (fun u => F n u+P u) := (fi n).add pi
  have i₂ : Integrable (fun u => 2*G n u) := (ig n).const_mul _
  rw [iden,integral_sub i₁ i₂,integral_add (fi n) pi,integral_const_mul]

/-- A single global error controls every detuning bin, even if the bin
is chosen anew at each momentum. This assertion concerns **areas**, not
pointwise maxima or unconstrained moments in the Lorentzian tails. -/
theorem uniform_bins {F : ℕ → ℝ → ℝ} {P : ℝ → ℝ} (fi : ∀ n, Integrable (F n))
    (pi : Integrable P)
    (L : Tendsto (fun n => ∫ u, |F n u-P u|) atTop (𝓝 0)) (A : ℕ → Set ℝ) :
    Tendsto (fun n => (∫ u in A n, F n u)-(∫ u in A n, P u)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [L.eventually (Iio_mem_nhds ep)] with n small
  rw [Real.dist_eq,sub_zero,←integral_sub (fi n).integrableOn pi.integrableOn]
  apply lt_of_le_of_lt _ small
  calc
    |∫ u in A n, F n u-P u| ≤ ∫ u in A n, |F n u-P u| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=volume.restrict (A n)) (fun u => F n u-P u)
    _ ≤ ∫ u, |F n u-P u| :=
      setIntegral_le_integral ((fi n).sub pi).abs (ae_of_all _ (fun _ => abs_nonneg _))

end Variation
namespace Windows

/-- The calibrated frequency density on one detector chart. The outer
band makes it integrable even in CFTs with a divergent raw UV total. -/
def scan (Ω : ℝ) (S : ℝ → ℝ → ℝ) (q c T : ℝ) : ℝ → ℝ :=
  truncPull (cut Ω S q) q c T

theorem scan_integrable {Ω q : ℝ} {S : ℝ → ℝ → ℝ}
    (h : IntegrableOn (S q) (band Ω)) (qn : q≠0) (c T : ℝ) :
    Integrable (scan Ω S q c T) :=
  trunc_integrable (cut_integrable.mpr h) qn _ _

theorem scan_nonnegative (Ω c T q : ℝ) {S : ℝ → ℝ → ℝ}
    (ns : ∀ ω, 0≤S q ω) (u : ℝ) : 0≤scan Ω S q c T u :=
  trunc_nonnegative (fun ω => indicator_nonneg (fun ω _ => ns ω) ω) _ _ _ _

theorem scan_mass {Ω c T : ℝ} (S : ℝ → ℝ → ℝ) (q : ℝ) (tp : 0≤T) :
    (∫ u, scan Ω S q c T u) = peak Ω S q c T := truncIntegral _ _ _ tp

/-- Convert pointwise absorption and one integrated peak mass into L¹
control over the entire expanding detector chart. No assumption on
the longitudinal dispersion beyond the supplied data is introduced. -/
theorem scan_L1 {Ω s : ℝ} (Ωp : 0<Ω) {q T : ℕ → ℝ} {S : ℝ → ℝ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (tp : ∀ n, 0≤T n)
    (grow : Tendsto T atTop atTop) (narrow : Tendsto (fun n => q n*T n) atTop (𝓝 0))
    (is : ∀ n, IntegrableOn (S (q n)) (band Ω)) (ns : ∀ n ω, 0≤S (q n) ω)
    {P : ℝ → ℝ} (pi : Integrable P) (pn : ∀ u, 0≤P u)
    (pt : ∀ᵐ u : ℝ, Tendsto (fun n => pull (cut Ω S (q n)) (q n) s u) atTop (𝓝 (P u)))
    (mass : Tendsto (fun n => rawPeak S (q n) s (T n)) atTop (𝓝 (∫ u, P u))) :
    Tendsto (fun n => ∫ u, |scan Ω S (q n) s (T n) u-P u|) atTop (𝓝 0) := by
  apply Variation.density_L1
    (fun n => scan_integrable (is n) (qp n).ne' _ _) pi
    (fun n => scan_nonnegative Ω _ _ _ (ns n)) pn
  · filter_upwards [pt] with u hu
    apply hu.congr'
    filter_upwards [grow.eventually (eventually_gt_atTop |u|)] with n h
    have m : u∈Ioc (-(T n)) (T n) := ⟨by linarith [neg_abs_le u],(le_abs_self u).trans h.le⟩
    simp [scan,truncPull,m]
  · apply mass.congr'
    filter_upwards [eventually_unclipped (c:=s) Ωp qz narrow S] with n h
    rw [scan_mass S _ (tp n)]
    exact h.symm

end Windows
end AdS4CFT3.Planar.Hydro.Spectral
