import AdS4CFT3.HydroDensityThermalLines
import AdS4CFT3.HydroSpectralDisjointWindows

/-!
# The three modes give a rigorous lower bound on the *measured* total weight

Positivity and integrability of the measured Wightman spectra are enough.
We do not assume UV tightness, neglect nonhydrodynamic modes or interchange
the fixed-detuning limit with a global frequency integral. The central value
at exactly ω=0 is irrelevant for Lebesgue integration. This is a bound
for ordinary spectral densities; isolated additional positive atoms can
instead be added to the total and cannot sharpen the bound downwards.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology ENNReal Interval
namespace AdS4CFT3.Planar.Hydro.Spectral

def triProfile (β h b d γ u : ℝ) : ℝ :=
  brillouin β b γ u + rayleigh β h d u + brillouin β b γ u

theorem tri_integrable {β h b d γ : ℝ} (dp : 0<d) (gp : 0<γ) :
    Integrable (triProfile β h b d γ) :=
  ((line_integrable _ gp).add (line_integrable _ dp)).add (line_integrable _ gp)

theorem tri_nonnegative {β h b d γ : ℝ} (hb : 0<β) (bp : 0≤b)
    (dp : 0<d) (gp : 0<γ) (u : ℝ) : 0≤triProfile β h b d γ u := by
  unfold triProfile brillouin rayleigh line
  positivity

theorem three_profile_mass {β h b d γ : ℝ} (dp : 0<d) (gp : 0<γ) :
    (∫ u, triProfile β h b d γ u) =
      π*((2/β)*h^2/d)+2*π*((2/β)*b) := by
  have si := line_integrable ((2/β)*b) gp
  have ci := line_integrable ((2/β)*h^2/d) dp
  change (∫ u : ℝ, ((line ((2/β)*b) γ + line ((2/β)*h^2/d) d) +
    line ((2/β)*b) γ) u) = _
  rw [integral_add' (si.add ci) si, integral_add' si ci, line_mass _ gp, line_mass _ dp]
  ring

private theorem positive_q_punct {q : ℕ → ℝ} (qp : ∀ n, 0<q n)
    (qz : Tendsto q atTop (𝓝 0)) : Tendsto q atTop realPunct :=
  tendsto_nhdsWithin_iff.mpr ⟨qz, Eventually.of_forall (fun n => (qp n).ne')⟩

/-- At every detuning except the central origin, the *sum of the pullbacks*
has a known pointwise limit along any positive momentum sequence. This
does not superpose three retarded functions at a single frequency. -/
theorem triple_limit {χ : ℝ → ℝ → ℂ} {β h b d γ c : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (dp : 0<d) (gp : 0<γ)
    (cs : c^2=1/2) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B)
    {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    {u : ℝ} (un : u≠0) :
    Tendsto (fun n => Windows.triple (S (q n)) (q n) c u)
      atTop (𝓝 (triProfile β h b d γ u)) := by
  have qt := positive_q_punct qp qz
  have pcs := side_line rays gp hb cs u H
  have mcs := side_line rays gp hb (show (-c)^2=1/2 by simpa using cs) u H
  have cen := central_line rays dp hb un H
  apply (((mcs.comp qt).add (cen.comp qt)).add (pcs.comp qt)).congr
  intro n
  have ch (v : ℝ) : Windows.chart (q n) v u = soundFreq v u (q n) := by
    unfold Windows.chart soundFreq; ring
  have ze : Windows.chart (q n) 0 u=heatFreq u (q n) := by
    simp [Windows.chart,heatFreq]
  change _ = Windows.triple (S (q n)) (q n) c u
  unfold Windows.triple Windows.pull
  rw [ch (-c),ze,ch c]
  rfl

/-- Full-frequency lower bound without assuming a full-frequency fluid
model. The order is: fixed detuning cutoff, small momentum, then cutoff→∞. -/
theorem physical_mass_lower_bound {χ : ℝ → ℝ → ℂ} {β h b d γ c : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (bp : 0≤b) (dp : 0<d) (gp : 0<γ)
    (cp : 0<c) (cs : c^2=1/2) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B)
    {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    (iS : ∀ n, Integrable (S (q n))) (nS : ∀ n ω, 0 ≤ S (q n) ω) :
    ENNReal.ofReal (π*((2/β)*h^2/d)+2*π*((2/β)*b)) ≤
      liminf (fun n => ENNReal.ofReal (∫ ω, S (q n) ω)) atTop := by
  let P := triProfile β h b d γ
  have iP : Integrable P := tri_integrable dp gp
  have nP (u : ℝ) : 0≤P u := tri_nonnegative hb bp dp gp u
  have bound (T : ℝ) (tp : 0≤T) :
      ENNReal.ofReal (∫ u in Ioc (-T) T, P u) ≤
        liminf (fun n => ENNReal.ofReal (∫ ω, S (q n) ω)) atTop := by
    apply Windows.measured_lower_window (c:=c) qp qz cp tp iS nS iP nP
    filter_upwards [(volume.restrict (Ioc (-T) T)).ae_ne (0:ℝ)] with u un
    exact triple_limit rays hb dp gp cs H qp qz un
  have win := intervalIntegral_tendsto_integral (a:=fun T:ℝ => -T)
    (b:=fun T:ℝ => T) iP tendsto_neg_atTop_atBot tendsto_id
  have mass : (∫ u, P u)=π*((2/β)*h^2/d)+2*π*((2/β)*b) :=
    three_profile_mass dp gp
  rw [← mass]
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp win)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T tp
  change ENNReal.ofReal (∫ u in -T..T, P u) ≤ _
  rw [intervalIntegral.integral_of_le (neg_le_self tp)]
  exact bound T tp

end AdS4CFT3.Planar.Hydro.Spectral
