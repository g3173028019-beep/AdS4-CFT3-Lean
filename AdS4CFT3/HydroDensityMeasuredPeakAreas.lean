import AdS4CFT3.HydroDensityMovingWindows
import AdS4CFT3.HydroDensityRNBandMeasurement

/-!
# Landau–Placzek ratio for *measured* finite-momentum spectral windows

The earlier equality for the limiting Rayleigh/Brillouin profiles is
not by itself an assertion about integrated data. Here Fatou, positivity,
window separation and a static infrared budget imply that the three
finite-momentum **bare frequency integrals** converge individually.
Their ratio is consequently the isobaric/isochoric heat-capacity ratio
minus one, where both capacities were obtained from derivatives along
actual charged RN equation-of-state curves.
-/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral

def rawPeak (S : ℝ → ℝ → ℝ) (q s T : ℝ) : ℝ :=
  ∫ ω in Windows.window q s T, S q ω

def centerDose (β h d : ℝ) := π*((2/β)*h^2/d)
def sideDose (β b : ℝ) := π*((2/β)*b)

/-- A threshold lying strictly below one branch's area eventually falls
below that branch's integrated intensity; no static sum is needed yet. -/
private theorem branch_lower {Ω z : ℝ} {q T : ℕ → ℝ} {S : ℝ → ℝ → ℝ}
    (qp : ∀ n, 0<q n) (tp : ∀ n, 0≤T n) (grow : Tendsto T atTop atTop)
    (is : ∀ n, IntegrableOn (S (q n)) (band Ω)) (ns : ∀ n ω, 0≤S (q n) ω)
    {P : ℝ → ℝ} (iP : Integrable P) (nP : ∀ u, 0≤P u)
    (rays : ∀ᵐ u : ℝ, Tendsto (fun n => Windows.pull (cut Ω S (q n)) (q n) z u)
      atTop (𝓝 (P u))) :
    Windows.lower (fun n => Windows.peak Ω S (q n) z (T n)) (∫ u, P u) := by
  have fi n : Integrable (cut Ω S (q n)) := cut_integrable.mpr (is n)
  have fn n (ω : ℝ) : 0≤cut Ω S (q n) ω := indicator_nonneg (fun ω _ => ns n ω) ω
  have lower := Windows.single_liminf qp tp grow fi fn iP nP rays
  exact Windows.lower_from_liminf (fun n => integral_nonneg (fn n)) lower

/-- A static weight can be provided by either a separately measured band
integral or by the independent static dispersion relation. A cutoff in
the physical frequency is fixed; the three detector windows move. -/
theorem Run.peak_allocation {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ}
    {q T : ℕ → ℝ} (E : Run β h b d γ c χ S B q) (Ωp : 0<Ω) (tp : ∀ n, 0≤T n)
    (grow : Tendsto T atTop atTop) (narrow : Tendsto (fun n => q n*T n) atTop (𝓝 0))
    (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (full : Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 (modeMass β h b d))) :
    Tendsto (fun n => rawPeak S (q n) (-c) (T n)) atTop (𝓝 (sideDose β b)) ∧
    Tendsto (fun n => rawPeak S (q n) 0 (T n)) atTop (𝓝 (centerDose β h d)) ∧
    Tendsto (fun n => rawPeak S (q n) c (T n)) atTop (𝓝 (sideDose β b)) := by
  have H := cut_thermal Ωp E.thermal
  have qt : Tendsto q atTop realPunct :=
    tendsto_nhdsWithin_iff.mpr ⟨E.long_wave,Eventually.of_forall fun n => (E.positive_momentum n).ne'⟩
  have sm : ∀ᶠ n in atTop, 2*q n*T n<c := by
    have t := narrow.const_mul 2
    rw [mul_zero] at t
    simpa only [mul_assoc] using t.eventually (Iio_mem_nhds E.cp)
  have hs : 0≤(2/β)*h^2/d := by have := E.temperature; have := E.dp; positivity
  have ss : 0≤(2/β)*b := by have := E.temperature; have := E.bp; positivity
  have central : Windows.lower (fun n => Windows.peak Ω S (q n) 0 (T n)) (centerDose β h d) := by
    have positive (u : ℝ) : 0≤rayleigh β h d u := by
      unfold rayleigh line; have := E.dp; positivity
    have pt : ∀ᵐ u : ℝ, Tendsto
        (fun n => Windows.pull (cut Ω S (q n)) (q n) 0 u) atTop (𝓝 (rayleigh β h d u)) := by
      filter_upwards [volume.ae_ne (0:ℝ)] with u un
      simpa only [Function.comp_def,Windows.pull,Windows.chart,mul_zero,zero_add,heatFreq] using
        (central_line E.rays E.dp E.temperature un H).comp qt
    have z := branch_lower E.positive_momentum tp grow is E.spectral_positive
      (line_integrable _ E.dp) positive pt
    change Windows.lower _ (∫ u, line ((2/β)*h^2/d) d u) at z
    rwa [line_mass _ E.dp] at z
  have side (s : ℝ) (sc : s^2=1/2) :
      Windows.lower (fun n => Windows.peak Ω S (q n) s (T n)) (sideDose β b) := by
    have positive (u : ℝ) : 0≤brillouin β b γ u := by
      unfold brillouin line; have := E.gp; positivity
    have pt (u : ℝ) : Tendsto (fun n => Windows.pull (cut Ω S (q n)) (q n) s u)
        atTop (𝓝 (brillouin β b γ u)) := by
      apply ((side_line E.rays E.gp E.temperature sc u H).comp qt).congr
      intro n
      have iden : soundFreq s u (q n) = Windows.chart (q n) s u := by
        unfold soundFreq Windows.chart; ring
      change (q n)^2*cut Ω S (q n) (soundFreq s u (q n))=_
      rw [iden]; rfl
    have z := branch_lower E.positive_momentum tp grow is E.spectral_positive
      (line_integrable _ E.gp) positive (ae_of_all _ pt)
    change Windows.lower _ (∫ u, line ((2/β)*b) γ u) at z
    rwa [line_mass _ E.gp] at z
  have up := sm.mono (fun n h => Windows.sum_peaks_le (is n) (E.spectral_positive n)
    (E.positive_momentum n) E.cp h)
  have eq : modeMass β h b d = sideDose β b + centerDose β h d + sideDose β b := by
    unfold modeMass sideDose centerDose; ring
  rw [eq] at full
  obtain ⟨a,z,p⟩ := Windows.allocation (side (-c) (by simpa using E.cs)) central
    (side c E.cs) up full
  exact ⟨a.congr' (Windows.eventually_unclipped Ωp E.long_wave narrow S),
    z.congr' (Windows.eventually_unclipped Ωp E.long_wave narrow S),
    p.congr' (Windows.eventually_unclipped Ωp E.long_wave narrow S)⟩

/-- No other frequencies in the fixed physical band carry a residual
O(1) weight once the three measured windows have been removed. -/
theorem Run.leftover_vanishes {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ}
    {q T : ℕ → ℝ} (E : Run β h b d γ c χ S B q) (Ωp : 0<Ω) (tp : ∀ n, 0≤T n)
    (grow : Tendsto T atTop atTop) (narrow : Tendsto (fun n => q n*T n) atTop (𝓝 0))
    (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (full : Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 (modeMass β h b d))) :
    Tendsto (fun n => irWeight Ω S (q n) -
      (rawPeak S (q n) (-c) (T n) + rawPeak S (q n) 0 (T n) + rawPeak S (q n) c (T n)))
      atTop (𝓝 0) := by
  obtain ⟨l,z,r⟩ := E.peak_allocation Ωp tp grow narrow is full
  have eq : modeMass β h b d-(sideDose β b+centerDose β h d+sideDose β b)=0 := by
    unfold modeMass sideDose centerDose; ring
  simpa only [eq] using full.sub ((l.add z).add r)

/-- Conditional only on an actual global thermal dispersive extension
and ordinary positive spectral densities in the stated band. The
right side involves no spectral data: it differentiates two independent
curves at the charged black-brane thermodynamic state. -/
theorem measured_landau_placzek {Q r β c Ω : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (hb : 0<β) (Ωp : 0<Ω) {ν : ℂ} (nn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    {f : ℝ → ℝ → ℂ} (ext : sameResponse f (electric (sq_pos_of_pos qp) hot ν))
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement f β S B) {q T : ℕ → ℝ}
    (qpos : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (pos : ∀ n ω, 0≤S (q n) ω)
    (D : StaticDispersion β f S B q) (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (tp : ∀ n, 0≤T n) (grow : Tendsto T atTop atTop)
    (narrow : Tendsto (fun n => q n*T n) atTop (𝓝 0)) :
    Tendsto (fun n => rawPeak S (q n) 0 (T n) /
      (rawPeak S (q n) (-c) (T n)+rawPeak S (q n) c (T n))) atTop
      (𝓝 (RN.cp Q r/RN.cn Q r-1)) := by
  have h := sq_pos_of_pos qp
  have E := rn_run h hot hb nn cp cs ext H qpos qz pos
  have K := rn_mass_thermodynamic h hb
  have stat := E.band_limit Ωp D is (ext.static qz (rn_static_real h hot nn qpos qz)) K
  rw [K] at stat
  obtain ⟨l,z,p⟩ := E.peak_allocation Ωp tp grow narrow is stat
  have side : sideDose β (RN.soundWeight (Q^2)) = RN.sideArea (Q^2) β := (RN.side_area h β).symm
  have cen : centerDose β (RN.horizonOverlap (Q^2)) (RN.diffWidth (Q^2)) =
      RN.centralArea (Q^2) β := (RN.central_area h β).symm
  rw [side] at l p
  rw [cen] at z
  have posA := (RN.side_and_central_positive h hot hb).2
  have out := z.div (l.add p) (by positivity)
  rwa [←two_mul,RN.landau_placzek_heat_capacity qp rp hot hb] at out

end AdS4CFT3.Planar.Hydro.Spectral
