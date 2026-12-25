import AdS4CFT3.HydroDensitySpectralVariation

/-!
# Inferring intrinsic linewidths from actually integrated detector signals

The q^(3/2) isolation scale lies strictly between the microscopic peak
width q² and acoustic separation q. It is used only to prove uniform
convergence in detuning-bin weight; the final experimental window has
any prescribed multiple of the Lorentzian width and uses no such cutoff.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology Interval ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral

inductive Branch | lowerSound | heat | upperSound

namespace Branch
def speed (c : ℝ) : Branch → ℝ
  | .lowerSound => -c
  | .heat => 0
  | .upperSound => c

def width (d γ : ℝ) : Branch → ℝ
  | .heat => d
  | _ => γ

def amplitude (β h b d : ℝ) : Branch → ℝ
  | .heat => (2/β)*h^2/d
  | _ => (2/β)*b

theorem width_positive {d γ : ℝ} (dp : 0<d) (gp : 0<γ) (e : Branch) :
    0<width d γ e := by cases e <;> assumption

theorem amplitude_nonnegative {β h b d : ℝ} (bp : 0<β) (bn : 0≤b) (dp : 0<d)
    (e : Branch) : 0≤amplitude β h b d e := by cases e <;> dsimp [amplitude] <;> positivity

end Branch

/-- In detuning coordinates T=1/√q; the physical half-width is q²/√q.
This is a construction, not an extra scale hierarchy assumption. -/
def isolator (q : ℝ) := (Real.sqrt q)⁻¹

theorem canonical_isolator {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    (∀ n, 0 ≤ isolator (q n)) ∧ Tendsto (fun n => isolator (q n)) atTop atTop ∧
      Tendsto (fun n => q n*isolator (q n)) atTop (𝓝 0) := by
  have s : Tendsto (fun n => Real.sqrt (q n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp qz
  have sp n := Real.sqrt_pos.mpr (qp n)
  have sm : Tendsto (fun n => Real.sqrt (q n)) atTop (𝓝[>](0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨s,Eventually.of_forall sp⟩
  refine ⟨fun n => (inv_pos.mpr (sp n)).le,tendsto_inv_nhdsGT_zero.comp sm,s.congr ?_⟩
  intro n
  unfold isolator
  field_simp [(sp n).ne']
  nlinarith [Real.sq_sqrt (qp n).le]

namespace Run
variable {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
variable (E : Run β h b d γ c χ S B q)
include E

/-- The two distinct acoustic signs are retained until after thermal
detailed balance; only their final positive area profiles coincide. -/
theorem branch_pullback (Ωp : 0<Ω) (e : Branch) :
    ∀ᵐ u : ℝ, Tendsto (fun n => Windows.pull (cut Ω S (q n)) (q n) (e.speed c) u)
      atTop (𝓝 (line (e.amplitude β h b d) (e.width d γ) u)) := by
  have qn : Tendsto q atTop realPunct :=
    tendsto_nhdsWithin_iff.mpr ⟨E.long_wave,Eventually.of_forall fun n => (E.positive_momentum n).ne'⟩
  have H := cut_thermal Ωp E.thermal
  have side {s : ℝ} (sc : s^2=1/2) (u : ℝ) :
      Tendsto (fun n => Windows.pull (cut Ω S (q n)) (q n) s u)
        atTop (𝓝 (brillouin β b γ u)) := by
    apply ((side_line E.rays E.gp E.temperature sc u H).comp qn).congr
    intro n
    have e : soundFreq s u (q n)=Windows.chart (q n) s u := by unfold soundFreq Windows.chart; ring
    change (q n)^2*cut Ω S (q n) (soundFreq s u (q n))=_
    rw [e]; rfl
  cases e with
  | lowerSound => exact ae_of_all _ (side (s:=-c) (by simpa using E.cs))
  | upperSound => exact ae_of_all _ (side E.cs)
  | heat =>
    filter_upwards [volume.ae_ne (0:ℝ)] with u un
    simpa only [Function.comp_def,Windows.pull,Windows.chart,mul_zero,zero_add,heatFreq,
      Branch.speed,Branch.amplitude,Branch.width,rayleigh] using
      (central_line E.rays E.dp E.temperature un H).comp qn

/-- L¹ in the resolved detuning chart. This upgrades the hydrodynamic
ray limits to uniform control of *all bounded-frequency-bin areas*
without requiring dominance of the family of measured spectra. -/
theorem calibrated_L1 (Ωp : 0<Ω) (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (full : Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 (modeMass β h b d))) (e : Branch) :
    Tendsto (fun n => ∫ u,
      |Windows.scan Ω S (q n) (e.speed c) (isolator (q n)) u -
       line (e.amplitude β h b d) (e.width d γ) u|) atTop (𝓝 0) := by
  obtain ⟨tp,grow,narrow⟩ := canonical_isolator E.positive_momentum E.long_wave
  obtain ⟨l,z,r⟩ := E.peak_allocation Ωp tp grow narrow is full
  have wp := e.width_positive E.dp E.gp
  have an := e.amplitude_nonnegative (h:=h) E.temperature E.bp E.dp
  apply Windows.scan_L1 Ωp E.positive_momentum E.long_wave tp grow narrow is E.spectral_positive
    (line_integrable _ wp) (fun u => by unfold line; positivity) (E.branch_pullback Ωp e)
  rw [line_mass _ wp]
  cases e with
  | lowerSound => exact l
  | upperSound => exact r
  | heat => exact z

end Run

/-- A fixed detuning bin eventually lies inside the isolator. This
permits replacing the instrument's clipped pullback by the true bare
integral over a physical q²-sized frequency window. -/
theorem scan_bin_eventually {Ω s L : ℝ} (Ωp : 0<Ω) (Lp : 0≤L) {q T : ℕ → ℝ}
    (qz : Tendsto q atTop (𝓝 0)) (grow : Tendsto T atTop atTop) (S : ℝ → ℝ → ℝ) :
    ∀ᶠ n in atTop, (∫ u in Ioc (-L) L, Windows.scan Ω S (q n) s (T n) u)
      = rawPeak S (q n) s L := by
  have narrow : Tendsto (fun n => q n*L) atTop (𝓝 0) := by simpa using qz.mul_const L
  have uncl := Windows.eventually_unclipped (c:=s) Ωp qz narrow S
  filter_upwards [grow.eventually (eventually_ge_atTop L),uncl] with n hT hw
  calc
    _ = ∫ u in Ioc (-L) L, Windows.pull (cut Ω S (q n)) (q n) s u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have mem : u ∈ Ioc (-(T n)) (T n) := ⟨(neg_le_neg hT).trans_lt hu.1,hu.2.trans hT⟩
      exact indicator_of_mem mem _
    _ = _ := (Windows.detuning_jacobian _ _ _ _ Lp).trans hw

/-- A detector spanning λ intrinsic half-widths yields the exact
arctangent cumulative area in the q→0 limit. At λ=1 this is one half
the corresponding isolated branch's full limiting area. -/
theorem Run.finite_width_measurement {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ}
    {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ} (E : Run β h b d γ c χ S B q)
    (Ωp : 0<Ω) (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (full : Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 (modeMass β h b d)))
    (e : Branch) {k : ℝ} (lp : 0≤k) :
    Tendsto (fun n => rawPeak S (q n) (e.speed c) (k*e.width d γ)) atTop
      (𝓝 (2*e.amplitude β h b d*Real.arctan k)) := by
  let A := e.amplitude β h b d
  let w := e.width d γ
  let z := e.speed c
  let L := k*w
  let F := fun n => Windows.scan Ω S (q n) z (isolator (q n))
  have wp : 0<w := e.width_positive E.dp E.gp
  have Lp : 0≤L := mul_nonneg lp wp.le
  obtain ⟨_,grow,_⟩ := canonical_isolator E.positive_momentum E.long_wave
  have L1 := E.calibrated_L1 Ωp is full e
  have fi (n : ℕ) : Integrable (F n) :=
    Windows.scan_integrable (is n) (E.positive_momentum n).ne' _ _
  have z := Variation.uniform_bins fi (line_integrable A wp) L1 (fun _ => Ioc (-L) L)
  have bandmass : (∫ u in Ioc (-L) L, line A w u) = 2*A*Real.arctan k := by
    rw [←intervalIntegral.integral_of_le (neg_le_self Lp)]
    exact line_central_window _ wp _
  have t := z.add_const (∫ u in Ioc (-L) L, line A w u)
  simp only [sub_add_cancel,zero_add,bandmass] at t
  exact t.congr' (scan_bin_eventually Ωp Lp E.long_wave grow S)

end AdS4CFT3.Planar.Hydro.Spectral
