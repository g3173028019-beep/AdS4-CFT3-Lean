import AdS4CFT3.HydroDensityPeakProfiles
import AdS4CFT3.HydroGibbsDensityKMS

/-!
# Rayleigh and Brillouin lines from the sourced RN correlator and KMS

No stochastic-fluid Ansatz is used. The Lorentzians follow from two
different blow-ups of the charged Einstein–Maxwell solution. The one
additional physical input is the thermal spectral interface (KMS and
the retarded commutator), stated for the measured pair, *before* taking
a limit. The inverse temperature β is expressed in the same time unit
as ω; the canonical response is dimensionless. Multiply intensities by
`r_h / g²` for the thermodynamic density normalisation.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral
abbrev realPunct : Filter ℝ := 𝓝[≠](0 : ℝ)

def heatFreq (u q : ℝ) : ℝ := q^2*u
def soundFreq (c u q : ℝ) : ℝ := q*(c+q*u)

/-- The two Wightman orderings may be supplied independently. A parity
identification is not used. No assumption here specifies a linewidth,
pole, residue, or static charge susceptibility. -/
def thermalMeasurement (χ : ℝ → ℝ → ℂ)
    (β : ℝ) (forward reverse : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), p.2 ≠ 0 →
    Gibbs.PairAt β p.2 (forward p.1 p.2) (reverse p.1 p.2)
      (χ p.1 p.2).im

/-- Interface to the independently solved *retarded* problem. It contains
no Wightman function and makes no assertion about integrated strengths.
An adapter for the project Einstein–Maxwell solution lives in
`HydroDensityActualThermal`. -/
structure AbsorptiveRays (χ : ℝ → ℝ → ℂ) (h b d γ : ℝ) : Prop where
  heat : ∀ u : ℝ, Tendsto (fun q : ℝ => (χ q (heatFreq u q)).im) realPunct
    (𝓝 (h^2*u/(d^2+u^2)))
  sound : ∀ {c : ℝ}, c^2=1/2 → ∀ u : ℝ,
    Tendsto (fun q : ℝ => q*(χ q (soundFreq c u q)).im) realPunct
      (𝓝 (b*c*γ/(γ^2+u^2)))

private theorem q_to_zero : Tendsto (fun q : ℝ => q) realPunct (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem q_ne_zero : ∀ᶠ q in realPunct, q ≠ 0 :=
  self_mem_nhdsWithin

private theorem heat_to_zero {u : ℝ} (un : u ≠ 0) :
    Tendsto (heatFreq u) realPunct (𝓝[≠]0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · change Tendsto (fun q : ℝ => q^2*u) _ _
    simpa only [zero_pow (by decide : 2≠0), zero_mul] using
      (q_to_zero.pow 2).mul_const u
  · filter_upwards [q_ne_zero] with q n using mul_ne_zero (pow_ne_zero 2 n) un

private theorem center_ne {c : ℝ} (cn : c ≠ 0) (u : ℝ) :
    ∀ᶠ q in realPunct, c+q*u ≠ 0 := by
  have T := (q_to_zero.mul_const u).const_add c
  rw [zero_mul, add_zero] at T
  exact T.eventually_ne cn

private theorem sound_to_zero {c : ℝ} (cn : c ≠ 0) (u : ℝ) :
    Tendsto (soundFreq c u) realPunct (𝓝[≠]0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · change Tendsto (fun q : ℝ => q*(c+q*u)) _ _
    simpa only [zero_mul, add_zero] using
      q_to_zero.mul ((q_to_zero.mul_const u).const_add c)
  · filter_upwards [q_ne_zero, center_ne cn u] with q nq nc using mul_ne_zero nq nc

private theorem on_ray {χ : ℝ → ℝ → ℂ} {β : ℝ}
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B)
    {ω : ℝ → ℝ} (t : Tendsto ω realPunct (𝓝[≠]0)) :
    ∀ᶠ q in realPunct, Gibbs.PairAt β (ω q) (S q (ω q)) (B q (ω q))
      (χ q (ω q)).im := by
  have p := q_to_zero.prodMk_nhds (tendsto_nhdsWithin_iff.mp t).1
  filter_upwards [p.eventually H, (tendsto_nhdsWithin_iff.mp t).2] with q hz nq
  exact hz nq

def rayleigh (β h d u : ℝ) : ℝ := line ((2/β)*h^2/d) d u

def brillouin (β b γ u : ℝ) : ℝ := line ((2/β)*b) γ u

/-- At nonzero real frequency detuning the true density correlator, with
a thermal interpretation, yields the central Rayleigh line. No assertion
about a possible zero-frequency atom is made by substituting u=0 into
an expression divided by ω. -/
theorem central_line {χ : ℝ → ℝ → ℂ} {β h b d γ : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (dp : 0<d) (hb : 0<β)
    {u : ℝ} (un : u≠0) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B) :
    Tendsto (fun q : ℝ => q^2*S q (heatFreq u q)) realPunct (𝓝 (rayleigh β h d u)) := by
  have wt := heat_to_zero un
  have k : ∀ᶠ _q in realPunct, (1 : ℝ)≠0 := Eventually.of_forall (fun _ => one_ne_zero)
  have A : Tendsto (fun q : ℝ => 1*(χ q (heatFreq u q)).im)
      realPunct (𝓝 (h^2*u/(d^2+u^2))) := by
    simpa only [one_mul, heatFreq] using rays.heat u
  have jac : Tendsto (fun q : ℝ => q^2/(1*heatFreq u q)) realPunct (𝓝 (1/u)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [q_ne_zero] with q qn
    unfold heatFreq
    field_simp [un, qn]
  have result := Gibbs.scaled_intensity hb.ne' wt k (on_ray H wt) A jac
  have width := dp.ne'
  have den : d^2 + u^2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos dp) (sq_nonneg _)).ne'
  have e : (2/β)*(h^2*u/(d^2+u^2))*(1/u) = rayleigh β h d u := by
    unfold rayleigh line
    field_simp [hb.ne', un, den, width] <;> ring
  rwa [e] at result

/-- Both signed branches produce the *same* positive acoustic peak after
detailed balance: the sign of the absorption is precisely compensated
by the signed frequency in the Bose factor. `u=0` is allowed here. -/
theorem side_line {χ : ℝ → ℝ → ℂ} {β h b d γ c : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (gp : 0<γ) (hb : 0<β)
    (hc : c^2=1/2) (u : ℝ) {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement χ β S B) :
    Tendsto (fun q : ℝ => q^2*S q (soundFreq c u q)) realPunct
      (𝓝 (brillouin β b γ u)) := by
  have cn : c≠0 := by rintro rfl; norm_num at hc
  have wt := sound_to_zero cn u
  have t := (q_to_zero.mul_const u).const_add c
  rw [zero_mul, add_zero] at t
  have jac : Tendsto (fun q : ℝ => q^2/(q*soundFreq c u q)) realPunct (𝓝 (1/c)) := by
    apply (tendsto_const_nhds.div t cn).congr'
    filter_upwards [q_ne_zero, center_ne cn u] with q n m
    change 1/(c+q*u)=q^2/(q*(q*(c+q*u)))
    field_simp [n,m] <;> ring
  have A := rays.sound hc u
  have result := Gibbs.scaled_intensity hb.ne' wt q_ne_zero (on_ray H wt) A jac
  have den : γ^2 + u^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos gp) (sq_nonneg _)).ne'
  have e : (2/β)*(b*c*γ/(γ^2+u^2))*(1/c) =
      brillouin β b γ u := by
    unfold brillouin line; field_simp [hb.ne', cn, den] <;> ring
  rwa [e] at result

end AdS4CFT3.Planar.Hydro.Spectral
