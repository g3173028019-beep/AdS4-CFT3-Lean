import AdS4CFT3.HydroDensityInfraredWeight

/-!
# Reweighting a thermal spectrum and detecting concentration

At the origin a continuous real weight with value one does not alter
the hydrodynamic rays. Applying positivity to two opposite perturbations
of a finite independently measured spectral budget then detects **signed**
test functions, with no tail model and no uniform integrability assumption.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral

def weigh (w : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (q ω : ℝ) : ℝ := w ω * S q ω
def weighResponse (w : ℝ → ℝ) (χ : ℝ → ℝ → ℂ) (q ω : ℝ) : ℂ :=
  (w ω : ℂ) * χ q ω

/-- Multiplication by a real frequency weight preserves the *spectral*
KMS and commutator identities. We make no analyticity/causality claim
about the artificially reweighted full complex response. -/
theorem weighted_pair {β : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ}
    (H : thermalMeasurement χ β S B) (w : ℝ → ℝ) :
    thermalMeasurement (weighResponse w χ) β (weigh w S) (weigh w B) := by
  filter_upwards [H] with p hp
  intro pn
  have pair := hp pn
  constructor
  · unfold weigh
    rw [pair.kms]
    ring
  · simp only [weighResponse,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,weigh]
    linear_combination w p.2 * pair.commutator

private theorem heat_frequency_zero (u : ℝ) :
    Tendsto (heatFreq u) realPunct (𝓝 0) := by
  have z : Tendsto (fun q : ℝ => q) realPunct (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun q : ℝ => q^2*u) _ _
  simpa using (z.pow 2).mul_const u

private theorem sound_frequency_zero (c u : ℝ) :
    Tendsto (soundFreq c u) realPunct (𝓝 0) := by
  have z : Tendsto (fun q : ℝ => q) realPunct (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun q : ℝ => q*(c+q*u)) _ _
  simpa using z.mul ((z.mul_const u).const_add c)

theorem weighted_rays {χ : ℝ → ℝ → ℂ} {h b d γ : ℝ}
    (rays : AbsorptiveRays χ h b d γ) {w : ℝ → ℝ}
    (hc : ContinuousAt w 0) (w0 : w 0=1) :
    AbsorptiveRays (weighResponse w χ) h b d γ := by
  constructor
  · intro u
    have L := (hc.tendsto.comp (heat_frequency_zero u)).mul (rays.heat u)
    simpa only [Function.comp_def,w0,one_mul,weighResponse,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] using L
  · intro c cs u
    have L := (hc.tendsto.comp (sound_frequency_zero c u)).mul (rays.sound cs u)
    simpa only [Function.comp_def,w0,one_mul,weighResponse,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,mul_left_comm]
      using L

def modeMass (β h b d : ℝ) := π*((2/β)*h^2/d)+2*π*((2/β)*b)

/-- Reweighting supplies a usable real lower bound even if the threshold
is negative. The measured integrals concern positive densities. -/
theorem weighted_eventual_lower {χ : ℝ → ℝ → ℂ} {β h b d γ c : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (bp : 0≤b) (dp : 0<d) (gp : 0<γ)
    (cp : 0<c) (cs : c^2=1/2) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B)
    {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    {w : ℝ → ℝ} (wc : ContinuousAt w 0) (w0 : w 0=1)
    (iS : ∀ n, Integrable (weigh w S (q n))) (nS : ∀ n ω, 0 ≤ weigh w S (q n) ω)
    {m : ℝ} (mlt : m<modeMass β h b d) :
    ∀ᶠ n in atTop, m < ∫ ω, weigh w S (q n) ω := by
  by_cases mp : 0≤m
  · have l := physical_mass_lower_bound (weighted_rays rays wc w0) hb bp dp gp
      cp cs (weighted_pair H w) qp qz iS nS
    have lt' := (ENNReal.ofReal_lt_ofReal_iff (mp.trans_lt mlt)).mpr mlt
    filter_upwards [eventually_lt_of_lt_liminf (lt'.trans_le l)] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
  · exact Eventually.of_forall fun n => (lt_of_not_ge mp).trans_le (integral_nonneg (nS n))

/-- Suppose the independently known budget for weight w tends to the
three-peak mass. Every signed spectral test v dominated by w and
vanishing continuously at zero then integrates to zero. The proof
uses only two positive tests w+v,w−v, so it is valid for UV-divergent
*unweighted* spectra as well. -/
theorem signed_zero_test {χ : ℝ → ℝ → ℂ} {β h b d γ c : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (bp : 0≤b) (dp : 0<d) (gp : 0<γ)
    (cp : 0<c) (cs : c^2=1/2) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B)
    {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    {w v : ℝ → ℝ} (wc : ContinuousAt w 0) (w0 : w 0=1)
    (vc : ContinuousAt v 0) (v0 : v 0=0) (dom : ∀ ω, |v ω| ≤ w ω)
    (nS : ∀ n ω, 0 ≤ S (q n) ω) (iw : ∀ n, Integrable (weigh w S (q n)))
    (iv : ∀ n, Integrable (weigh v S (q n)))
    (budget : Tendsto (fun n => ∫ ω, weigh w S (q n) ω) atTop (𝓝 (modeMass β h b d))) :
    Tendsto (fun n => ∫ ω, weigh v S (q n) ω) atTop (𝓝 0) := by
  let M := modeMass β h b d
  let W := fun n => ∫ ω, weigh w S (q n) ω
  let V := fun n => ∫ ω, weigh v S (q n) ω
  have plus (n : ℕ) : weigh (w + v) S (q n) =
      fun ω => weigh w S (q n) ω + weigh v S (q n) ω := by
    funext ω; simp [weigh,add_mul]
  have minus (n : ℕ) : weigh (w - v) S (q n) =
      fun ω => weigh w S (q n) ω - weigh v S (q n) ω := by
    funext ω; simp [weigh,sub_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have k : M-ε/2 < modeMass β h b d := by dsimp [M]; linarith
  have lo := weighted_eventual_lower rays hb bp dp gp cp cs H qp qz
    (wc.add vc) (by simp [w0,v0])
    (fun n => (plus n).symm ▸ (iw n).add (iv n))
    (fun n ω => mul_nonneg (by change 0≤w ω+v ω; linarith [(abs_le.mp (dom ω)).1]) (nS n ω)) k
  have hi := weighted_eventual_lower rays hb bp dp gp cp cs H qp qz
    (wc.sub vc) (by simp [w0,v0])
    (fun n => (minus n).symm ▸ (iw n).sub (iv n))
    (fun n ω => mul_nonneg (sub_nonneg.mpr (abs_le.mp (dom ω)).2) (nS n ω)) k
  have up : ∀ᶠ n in atTop, W n < M+ε/2 := budget.eventually (Iio_mem_nhds (by dsimp [M]; linarith))
  filter_upwards [lo,hi,up] with n l₁ l₂ uw
  rw [plus n,integral_add (iw n) (iv n)] at l₁
  rw [minus n,integral_sub (iw n) (iv n)] at l₂
  change M-ε/2 < W n + V n at l₁
  change M-ε/2 < W n - V n at l₂
  change dist (V n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

end AdS4CFT3.Planar.Hydro.Spectral
