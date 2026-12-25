import AdS4CFT3.HydroDensityPeakProfiles
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Separating acoustic and diffusive spectral weight without a UV bound

Fixed q²-sized windows around −cq, 0, +cq are disjoint at sufficiently
small *positive* momentum. Normalizing their three measured spectra by
the true frequency Jacobian permits one application of Fatou's lemma to
their **sum**. This obtains a lower bound and does not move a limit through
an unbounded integral. Any high-frequency spectral weight can only increase
the left-over mass.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.Windows

def window (q c T : ℝ) : Set ℝ := Ioc (q*c - q^2*T) (q*c + q^2*T)

def chart (q c u : ℝ) : ℝ := q*c + q^2*u

def pull (F : ℝ → ℝ) (q c u : ℝ) : ℝ := q^2*F (chart q c u)

def triple (F : ℝ → ℝ) (q c u : ℝ) : ℝ :=
  pull F q (-c) u + pull F q 0 u + pull F q c u

theorem pull_integrable {F : ℝ → ℝ} (hf : Integrable F) {q : ℝ}
    (qn : q ≠ 0) (c : ℝ) : Integrable (pull F q c) := by
  exact ((hf.comp_add_left (q*c)).comp_mul_left' (pow_ne_zero 2 qn)).const_mul _

theorem triple_integrable {F : ℝ → ℝ} (hf : Integrable F) {q : ℝ}
    (qn : q ≠ 0) (c : ℝ) : Integrable (triple F q c) :=
  ((pull_integrable hf qn (-c)).add (pull_integrable hf qn 0)).add (pull_integrable hf qn c)

theorem detuning_jacobian (F : ℝ → ℝ) (q c T : ℝ) (hT : 0 ≤ T) :
    (∫ u in Ioc (-T) T, pull F q c u) = ∫ ω in window q c T, F ω := by
  have ab : q*c-q^2*T ≤ q*c+q^2*T := by nlinarith [mul_nonneg (sq_nonneg q) hT]
  rw [← intervalIntegral.integral_of_le (neg_le_self hT)]
  unfold pull chart window
  rw [← intervalIntegral.integral_of_le ab, intervalIntegral.integral_const_mul]
  have S := intervalIntegral.smul_integral_comp_add_mul (a := -T) (b := T) F (q^2) (q*c)
  simpa only [smul_eq_mul, mul_neg, ←sub_eq_add_neg] using S

private theorem ordered {q c d T : ℝ} (h : q*c+q^2*T ≤ q*d-q^2*T) :
    Disjoint (window q c T) (window q d T) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact (not_lt_of_ge (h1.2.trans h)) h2.1

theorem separated {q c T : ℝ} (qp : 0<q) (cp : 0<c) (small : 2*q*T < c) :
    Disjoint (window q (-c) T) (window q 0 T) ∧
    Disjoint (window q (-c) T) (window q c T) ∧
    Disjoint (window q 0 T) (window q c T) := by
  have gap := mul_pos qp (sub_pos.mpr small)
  have mid := mul_pos qp cp
  constructor
  · apply ordered; nlinarith
  constructor <;> apply ordered <;> nlinarith

/-- At fixed finite detuning cutoff the physically disjoint windows cannot
carry more than the total nonnegative measured spectrum. -/
theorem finite_budget {F : ℝ → ℝ} (hf : Integrable F) (hF : ∀ ω, 0 ≤ F ω)
    {q c T : ℝ} (hT : 0≤T) (qp : 0<q) (cp : 0<c) (small : 2*q*T<c) :
    (∫ u in Ioc (-T) T, triple F q c u) ≤ ∫ ω, F ω := by
  obtain ⟨ab,ac,bc⟩ := separated qp cp small
  have m : MeasurableSet (window q 0 T) := measurableSet_Ioc
  have r : MeasurableSet (window q c T) := measurableSet_Ioc
  have iz := (pull_integrable hf qp.ne' 0).integrableOn (s := Ioc (-T) T)
  have il := (pull_integrable hf qp.ne' (-c)).integrableOn (s := Ioc (-T) T)
  have ir := (pull_integrable hf qp.ne' c).integrableOn (s := Ioc (-T) T)
  change (∫ u in Ioc (-T) T, ((pull F q (-c) + pull F q 0) + pull F q c) u) ≤ _
  rw [integral_add' (il.add iz) ir, integral_add' il iz]
  simp_rw [detuning_jacobian F q _ T hT]
  rw [← setIntegral_union ab m hf.integrableOn hf.integrableOn,
      ← setIntegral_union (disjoint_union_left.mpr ⟨ac,bc⟩) r hf.integrableOn hf.integrableOn]
  exact setIntegral_le_integral hf (ae_of_all _ hF)

/-- Transfer a.e. pointwise convergence in frequency to a liminf bound
on a whole detuning window. Positive finite-q functions and local
measurability suffice; no dominated-convergence assumption occurs. -/
theorem lower_window {ι : Type*} {l : Filter ι} [IsCountablyGenerated l] [l.NeBot]
    {G : ι → ℝ → ℝ} {P : ℝ → ℝ} {T : ℝ}
    (hm : ∀ i, IntegrableOn (G i) (Ioc (-T) T))
    (hn : ∀ i u, 0 ≤ G i u) (pi : IntegrableOn P (Ioc (-T) T))
    (pn : ∀ u, 0 ≤ P u)
    (conv : ∀ᵐ u ∂volume.restrict (Ioc (-T) T), Tendsto (fun i => G i u) l (𝓝 (P u))) :
    ENNReal.ofReal (∫ u in Ioc (-T) T, P u) ≤
      liminf (fun i => ENNReal.ofReal (∫ u in Ioc (-T) T, G i u)) l := by
  rw [ofReal_integral_eq_lintegral_ofReal pi (ae_of_all _ pn)]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (hm _) (ae_of_all _ (hn _))]
  calc
    _ = ∫⁻ u in Ioc (-T) T, liminf (fun i => ENNReal.ofReal (G i u)) l :=
      lintegral_congr_ae (conv.mono fun u hu =>
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' fun i => (hm i).aemeasurable.ennreal_ofReal

/-- Integrated lower bound for the total (possibly not uniformly bounded)
real-frequency weight along any positive sequence of momenta. The
abscissa T is fixed independently of q. -/
theorem measured_lower_window {F : ℕ → ℝ → ℝ} {q : ℕ → ℝ} {c T : ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (cp : 0<c) (hT : 0≤T)
    (iF : ∀ n, Integrable (F n)) (nF : ∀ n ω, 0≤F n ω)
    {P : ℝ → ℝ} (iP : Integrable P) (nP : ∀ u, 0 ≤ P u)
    (conv : ∀ᵐ u ∂volume.restrict (Ioc (-T) T),
      Tendsto (fun n => triple (F n) (q n) c u) atTop (𝓝 (P u))) :
    ENNReal.ofReal (∫ u in Ioc (-T) T, P u) ≤
      liminf (fun n => ENNReal.ofReal (∫ ω, F n ω)) atTop := by
  have sm : ∀ᶠ n in atTop, 2*q n*T<c := by
    have z := ((qz.const_mul 2).mul_const T)
    rw [mul_zero, zero_mul] at z
    exact z.eventually (Iio_mem_nhds cp)
  have pos (n : ℕ) (u : ℝ) : 0 ≤ triple (F n) (q n) c u := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (nF n _))
      (mul_nonneg (sq_nonneg _) (nF n _))) (mul_nonneg (sq_nonneg _) (nF n _))
  refine (lower_window (fun n => (triple_integrable (iF n) (qp n).ne' c).integrableOn)
    pos iP.integrableOn nP conv).trans ?_
  exact Filter.liminf_le_liminf (sm.mono fun n h =>
    ENNReal.ofReal_le_ofReal (finite_budget (iF n) (nF n) hT (qp n) cp h))

end AdS4CFT3.Planar.Hydro.Spectral.Windows
