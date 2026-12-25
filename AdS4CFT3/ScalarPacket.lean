import AdS4CFT3.ScalarSymbol

/-! Fractional holographic scalar response on continuum Fourier packets.
There is no finite-mode cutoff or C² hypothesis on the resulting source. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT CFT.Riesz MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

def phasedCos (θ : E3 → ℝ) (x ξ : E3) : ℝ := cos (2*π*⟪x,ξ⟫ + θ ξ)
def fourierPacket (g θ : E3 → ℝ) (x : E3) : ℝ := ∫ ξ : E3, g ξ * phasedCos θ x ξ

private theorem phase_bound (θ : E3 → ℝ) (x ξ : E3) : |phasedCos θ x ξ|≤1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
private theorem phase_meas {θ : E3 → ℝ} (hθ : Measurable θ) (x : E3) : Measurable (phasedCos θ x) := by
  unfold phasedCos; fun_prop

private theorem packet_int {g θ : E3 → ℝ} (hg : Integrable g) (hθ : Measurable θ) (x : E3) :
    Integrable (fun ξ : E3 => g ξ*phasedCos θ x ξ) :=
  hg.mul_bdd (phase_meas hθ x).aestronglyMeasurable (Eventually.of_forall (phase_bound θ x))

private theorem packet_continuous {g θ : E3 → ℝ} (hg : Integrable g) (hθ : Measurable θ) :
    Continuous (fourierPacket g θ) := by
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖)
    (fun x => (packet_int hg hθ x).aestronglyMeasurable) ?_ hg.norm ?_
  · exact fun x => Eventually.of_forall (fun ξ => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (phase_bound θ x ξ))
  · exact Eventually.of_forall (fun ξ => by unfold phasedCos; fun_prop)

private theorem packet_bound (g θ : E3 → ℝ) (hg : Integrable g) (x : E3) :
    |fourierPacket g θ x| ≤ ∫ ξ : E3, ‖g ξ‖ := by
  change ‖∫ ξ : E3, g ξ*phasedCos θ x ξ‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg.norm
  exact Eventually.of_forall (fun ξ => by dsimp; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (phase_bound θ x ξ))

private theorem phase_incr (θ : E3→ℝ) (x ξ v : E3) :
    phasedCos θ (x+v) ξ+phasedCos θ (x-v) ξ-2*phasedCos θ x ξ = -2*phasedCos θ x ξ*(1-cosineSource ξ v) := by
  unfold phasedCos cosineSource; rw [inner_add_left,inner_sub_left,mul_add,mul_sub,
    show 2*π*⟪x,ξ⟫+2*π*⟪v,ξ⟫+θ ξ=(2*π*⟪x,ξ⟫+θ ξ)+2*π*⟪v,ξ⟫ by ring,
    show 2*π*⟪x,ξ⟫-2*π*⟪v,ξ⟫+θ ξ=(2*π*⟪x,ξ⟫+θ ξ)-2*π*⟪v,ξ⟫ by ring,
    Real.cos_add, Real.cos_sub]; ring

private def J (d : ℝ) (g θ : E3→ℝ) (x ξ v : E3) : ℝ :=
  (-2*g ξ*phasedCos θ x ξ) * (power d v*(1-cosineSource ξ v))

private theorem density_packet {d : ℝ} {g θ : E3→ℝ} (hg : Integrable g) (hθ : Measurable θ) (x v : E3) :
    fractionalDensity d 0 (fourierPacket g θ) x v = ∫ ξ, J d g θ x ξ v := by
  have hi (y : E3) := packet_int hg hθ y
  have hab : Integrable (fun ξ => g ξ*phasedCos θ (x+v) ξ+g ξ*phasedCos θ (x-v) ξ) := (hi _).add (hi _)
  have hinc : symmetricIncrement (fourierPacket g θ) x v = ∫ ξ, (-2*g ξ*phasedCos θ x ξ)*(1-cosineSource ξ v) := by
    unfold symmetricIncrement fourierPacket
    calc
      _ = ∫ ξ, (g ξ*phasedCos θ (x+v) ξ+g ξ*phasedCos θ (x-v) ξ)-2*(g ξ*phasedCos θ x ξ) := by
        rw [integral_sub hab ((hi x).const_mul 2), integral_add (hi _) (hi _), integral_const_mul]
      _ = _ := by apply integral_congr_ae; exact Eventually.of_forall (fun ξ => by linear_combination (g ξ)*phase_incr θ x ξ v)
  rw [fractionalDensity,hinc,←integral_const_mul]
  apply integral_congr_ae; refine Eventually.of_forall (fun ξ => ?_)
  unfold J power; simp only [zero_pow (by decide : 2≠0),add_zero]
  rw [←rpow_natCast ‖v‖ 2,←rpow_mul (norm_nonneg _)]; push_cast
  rw [show (2:ℝ)*(-d)=-(2*d) by ring]; ring

private theorem packet_joint {s : ℝ} (hs : 0<s) (hs' : s<1) (x : E3) {g θ : E3→ℝ}
    (hgm : Measurable g) (hθ : Measurable θ)
    (hw : Integrable (fun ξ : E3 => |g ξ| *(π^2*‖ξ‖^2)^s)) :
    Integrable (Function.uncurry (J (3/2+s) g θ x)) (volume.prod volume) := by
  let d := 3/2+s
  have hd : 3/2<d := by dsimp [d]; linarith
  have hd' : d<5/2 := by dsimp [d]; linarith
  have hpos := (kernelMass_pos hd).le
  have hγ : 0≤Gamma (1-s)/(s*Gamma s) := div_nonneg (Gamma_pos_of_pos (by linarith)).le (mul_nonneg hs.le (Gamma_pos_of_pos hs).le)
  have hmeas : Measurable (Function.uncurry (J d g θ x)) := by
    change Measurable (fun p : E3×E3 => (-2*g p.1*phasedCos θ x p.1)*(power d p.2*(1-cosineSource p.1 p.2)))
    unfold phasedCos cosineSource power; fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · refine Eventually.of_forall (fun ξ => ?_)
    change Integrable (fun v : E3 => (-2*g ξ*phasedCos θ x ξ)*(power d v*(1-cosineSource ξ v)))
    exact (oscillation_integrable hd hd' ξ).const_mul (-2*g ξ*phasedCos θ x ξ)
  · apply (hw.const_mul (2*kernelMass d*(Gamma (1-s)/(s*Gamma s)))).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    refine Eventually.of_forall (fun ξ => ?_)
    have hosc (v : E3) : 0≤power d v*(1-cosineSource ξ v) := mul_nonneg (power_nonneg _ _) (sub_nonneg.mpr (cos_le_one _))
    have hmoment := (div_eq_iff (kernelMass_pos hd).ne').1 (normalized_cosine_moment hs hs' ξ)
    have hnorm : (∫ v : E3, ‖J d g θ x ξ v‖) = |-2*g ξ*phasedCos θ x ξ| *(-spectralResponse s ξ*kernelMass d) := by
      rw [←hmoment, ←integral_const_mul]
      apply integral_congr_ae; refine Eventually.of_forall (fun v => ?_)
      change |(-2*g ξ*phasedCos θ x ξ)*(power d v*(1-cosineSource ξ v))| = _
      rw [abs_mul,abs_of_nonneg (hosc v)]
    change ‖∫ v : E3, ‖J d g θ x ξ v‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _), hnorm]
    have hcoeff : |-2*g ξ*phasedCos θ x ξ| ≤ 2*|g ξ| := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) (phase_bound θ x ξ)
    rw [show -spectralResponse s ξ=(Gamma (1-s)/(s*Gamma s))*(π^2*‖ξ‖^2)^s by unfold spectralResponse; ring]
    apply (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (mul_nonneg hγ (rpow_nonneg (by positivity) _)) hpos)).trans
    ring_nf; exact le_rfl

/-- Wavepacket extension of the Fourier multiplier. An L¹ amplitude with a
finite 2s-th absolute spectral moment and arbitrary measurable phase suffices:
the physical source can be rougher than C². The singular kernel is absolutely
integrable pointwise, and all swaps of cutoff/continuum are controlled. -/
theorem canonical_fourier_packet {s : ℝ} (hs : 0<s) (hs' : s<1) (x : E3) {g θ : E3→ℝ}
    (hgm : Measurable g) (hg : Integrable g) (hθ : Measurable θ)
    (hw : Integrable (fun ξ : E3 => |g ξ| *(π^2*‖ξ‖^2)^s)) :
    Tendsto (subtractedRadialResponse (3/2+s) (sourcedField (3/2+s) (fourierPacket g θ) x))
      (𝓝[>] 0) (𝓝 ((2*s)*∫ ξ : E3, g ξ*spectralResponse s ξ*phasedCos θ x ξ)) := by
  let d := 3/2+s
  have hd : 3/2<d := by dsimp [d]; linarith
  have hj := packet_joint hs hs' x hgm hθ hw
  have hi : Integrable (fractionalDensity d 0 (fourierPacket g θ) x) :=
    hj.integral_prod_right.congr (Eventually.of_forall fun v => (density_packet hg hθ x v).symm)
  have H := canonical_fractional_response_of_integrable hd x (packet_continuous hg hθ) (packet_bound g θ hg) hi
  have hcoeff : (1/(2*kernelMass d))*(∫ v, fractionalDensity d 0 (fourierPacket g θ) x v) =
      ∫ ξ : E3, g ξ*spectralResponse s ξ*phasedCos θ x ξ := by
    simp_rw [density_packet hg hθ x]
    rw [←integral_integral_swap hj,←integral_const_mul]
    apply integral_congr_ae; refine Eventually.of_forall (fun ξ => ?_)
    have hmoment := (div_eq_iff (kernelMass_pos hd).ne').1 (normalized_cosine_moment hs hs' ξ)
    simp only [J,integral_const_mul,hmoment]
    field_simp [(kernelMass_pos hd).ne']
  rw [show 2*d-3=2*s by dsimp [d]; ring, show 2*s/(2*kernelMass d)=(2*s)*(1/(2*kernelMass d)) by ring,
    mul_assoc,hcoeff] at H
  exact H

#print axioms canonical_fourier_packet
end
end AdS4CFT3.Scalar
