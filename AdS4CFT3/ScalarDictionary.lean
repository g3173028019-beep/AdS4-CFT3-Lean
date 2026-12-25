import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The free scalar dictionary in a four-dimensional Poincaré patch

All quantities below are dimensionless: μ = m²L² and q is the Euclidean
boundary momentum magnitude. The supplied geometric input is the local
Poincaré metric L²(dz²+dx²)/z². We work with its Fourier-mode
Klein-Gordon operator, not a postulated bulk/boundary equivalence.

The results concern exact indicial powers, local radial integrability and a
classical source/response map. They do not assert global stability, a
self-adjoint quantization, or an interacting ABJM/M-theory equivalence.
-/

namespace AdS4CFT3.Scalar

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- L²(∇²−m²) on one Euclidean three-momentum mode in the Poincaré patch. -/
def radialKG (μ q : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  z^2 * (deriv (deriv f) z - q^2 * f z) - 2 * z * deriv f z - μ * f z

private theorem rpow_step {z : ℝ} (hz : 0 < z) (d : ℝ) :
    z * z ^ (d - 1) = z ^ d := by
  calc
    z * z ^ (d - 1) = z ^ (d - 1) * z ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
    _ = z ^ (d - 1 + 1) := (Real.rpow_add hz _ _).symm
    _ = z ^ d := by rw [sub_add_cancel]

/-- Exact residual, with the z²q² contribution intact; derivatives are actual
real derivatives. At q=0 this is not merely a leading-order approximation. -/
theorem radialKG_power (μ q d : ℝ) {z : ℝ} (hz : 0 < z) :
    radialKG μ q (fun x : ℝ => x ^ d) z =
      (d * (d-3) - μ - z^2 * q^2) * z ^ d := by
  have h₂ : deriv (deriv (fun x : ℝ => x ^ d)) z =
        d * ((d-1) * z ^ ((d-1)-1)) := by
    rw [Real.deriv_rpow_const']
    exact ((Real.hasDerivAt_rpow_const (x := z) (p := d-1)
      (Or.inl hz.ne')).const_mul d).deriv
  unfold radialKG
  rw [h₂, Real.deriv_rpow_const]
  calc
    _ = d*(d-1)*(z*(z*z^((d-1)-1))) - 2*d*(z*z^(d-1)) -
        μ*z^d - z^2*q^2*z^d := by ring
    _ = _ := by rw [rpow_step hz (d-1), rpow_step hz d]; ring

/-- For arbitrary fixed momentum this really is the near-boundary indicial
equation: the normalized KG residual tends to the indicial polynomial. -/
theorem indicial_limit (μ q d : ℝ) :
    Tendsto (fun z : ℝ => radialKG μ q (fun x : ℝ => x ^ d) z / z ^ d)
      (𝓝[>] (0 : ℝ)) (𝓝 (d*(d-3)-μ)) := by
  have heq : (fun z : ℝ => radialKG μ q (fun x : ℝ => x ^ d) z / z ^ d)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun z : ℝ => d*(d-3)-μ-z^2*q^2) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [radialKG_power μ q d hz]
    exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hz _).ne'
  have hc : Continuous (fun z : ℝ => d*(d-3)-μ-z^2*q^2) := by fun_prop
  have ht := (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
    (s := Set.Ioi 0)
  exact (tendsto_congr' heq).2 (by simpa using ht.tendsto)

/-- Positive-depth powers solve the zero-momentum equation iff the mass and
dimension obey the AdS₄ indicial equation. -/
theorem zero_mode_power_iff (μ d : ℝ) {z : ℝ} (hz : 0 < z) :
    radialKG μ 0 (fun x : ℝ => x ^ d) z = 0 ↔ d*(d-3) = μ := by
  rw [radialKG_power μ 0 d hz]
  simp [(Real.rpow_pos_of_pos hz d).ne', sub_eq_zero]

def dimPlus (μ : ℝ) : ℝ := 3 / 2 + Real.sqrt (9 / 4 + μ)
def dimMinus (μ : ℝ) : ℝ := 3 / 2 - Real.sqrt (9 / 4 + μ)

/-- The real exponents consist of exactly the two roots (which can coincide). -/
theorem dimensions_iff {μ d : ℝ} (hμ : -(9/4 : ℝ) ≤ μ) :
    d*(d-3) = μ ↔ d = dimPlus μ ∨ d = dimMinus μ := by
  let ν := Real.sqrt (9/4 + μ)
  have hν : ν^2 = 9/4 + μ := Real.sq_sqrt (by linarith)
  change d*(d-3) = μ ↔ d = 3/2 + ν ∨ d = 3/2 - ν
  have hf : (d-(3/2+ν))*(d-(3/2-ν)) = d*(d-3)-μ := by nlinarith
  constructor
  · intro h
    have hp : (d-(3/2+ν))*(d-(3/2-ν)) = 0 := by rw [hf, h, sub_self]
    simpa [sub_eq_zero] using (mul_eq_zero.mp hp)
  · rintro (h|h) <;> rw [h] <;> nlinarith

/-- The BF value here is derived as the threshold for real powers;
this is not in itself the global BF stability theorem. -/
theorem bf_iff_real_indicial_root (μ : ℝ) :
    -(9/4 : ℝ) ≤ μ ↔ ∃ d : ℝ, d*(d-3) = μ := by
  constructor
  · intro h
    exact ⟨dimPlus μ, (dimensions_iff h).2 (Or.inl rfl)⟩
  · rintro ⟨d, hd⟩
    nlinarith [sq_nonneg (d - 3/2)]

/-- Poincaré-patch KG inner product density in the radial direction for
a leading z^d falloff, after removing its constant frequency/volume factor. -/
def locallyNormalizable (d ε : ℝ) : Prop :=
  IntegrableOn (fun z : ℝ => z ^ (2*d-2)) (Set.Ioo 0 ε)

/-- Local radial integrability, not a statement about infinity or about the
normalizability of a boundary plane wave over the full spatial plane. -/
theorem locallyNormalizable_iff {d ε : ℝ} (hε : 0 < ε) :
    locallyNormalizable d ε ↔ 1/2 < d := by
  unfold locallyNormalizable
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hε]
  constructor <;> intro h <;> linarith

/-- Above BF, the slower branch is locally KG-normalizable exactly up to
but not including m²L² = −5/4. Requiring strict separation of the two roots
additionally excludes the BF endpoint. -/
theorem slow_normalizable_iff {μ ε : ℝ} (hμ : -(9/4 : ℝ) ≤ μ) (hε : 0 < ε) :
    locallyNormalizable (dimMinus μ) ε ↔ μ < -(5/4 : ℝ) := by
  rw [locallyNormalizable_iff hε]
  unfold dimMinus
  have hs := Real.sq_sqrt (show 0 ≤ (9/4 : ℝ)+μ by linarith)
  have hp := Real.sqrt_nonneg ((9/4 : ℝ)+μ)
  constructor
  · intro h
    have h' : 0 < (1-Real.sqrt (9/4+μ)) * (1+Real.sqrt (9/4+μ)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · intro h
    by_contra! h'
    have h'' := mul_nonneg (show 0 ≤ Real.sqrt (9/4+μ)-1 by linarith)
      (show 0 ≤ Real.sqrt (9/4+μ)+1 by linarith)
    nlinarith

theorem fast_normalizable {μ ε : ℝ} (hε : 0 < ε) :
    locallyNormalizable (dimPlus μ) ε := by
  rw [locallyNormalizable_iff hε]
  unfold dimPlus
  linarith [Real.sqrt_nonneg ((9/4 : ℝ)+μ)]

/-- Conjugating the conformally coupled KG equation by the defining function
z reduces it to the flat harmonic mode equation u''−q²u=0. -/
theorem conformal_conjugacy (q z : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : DifferentiableAt ℝ (deriv u) z) :
    radialKG (-2) q (fun t => t * u t) z = z^3 * (deriv (deriv u) z - q^2 * u z) := by
  have hfirst : deriv (fun t : ℝ => t * u t) = fun t => u t + t * deriv u t := by
    funext t
    simpa only [Pi.mul_def, Pi.add_def, id_eq, one_mul] using ((hasDerivAt_id t).mul (hu t).hasDerivAt).deriv
  have hsecond : deriv (fun t : ℝ => u t + t * deriv u t) z =
      deriv u z + (deriv u z + z * deriv (deriv u) z) := by
    simpa only [Pi.mul_def, Pi.add_def, id_eq, one_mul] using
      ((hu z).hasDerivAt.add ((hasDerivAt_id z).mul hu'.hasDerivAt)).deriv
  unfold radialKG
  rw [hfirst, hsecond]
  ring

/-- Regular (decreasing for q>0), unit-source rescaled radial profile. -/
def profile (q z : ℝ) : ℝ := Real.exp (-q * z)

theorem profile_hasDerivAt (q z : ℝ) :
    HasDerivAt (profile q) (-q * profile q z) z := by
  change HasDerivAt (fun t : ℝ => Real.exp (-q*t)) (-q*Real.exp (-q*z)) z
  simpa only [id_eq, mul_one, mul_comm (Real.exp _) (-q)] using
    ((hasDerivAt_id z).const_mul (-q)).exp

theorem profile_deriv (q : ℝ) : deriv (profile q) = fun z => -q * profile q z := by
  funext z
  exact (profile_hasDerivAt q z).deriv

theorem profile_second (q z : ℝ) : deriv (deriv (profile q)) z = q^2 * profile q z := by
  rw [profile_deriv]
  calc
    _ = -q * (-q * profile q z) := ((profile_hasDerivAt q z).const_mul (-q)).deriv
    _ = _ := by ring

theorem conformal_mode_solves (q z : ℝ) :
    radialKG (-2) q (fun t => t * profile q t) z = 0 := by
  have hf : Differentiable ℝ (profile q) := fun t => (profile_hasDerivAt q t).differentiableAt
  have hf' : DifferentiableAt ℝ (deriv (profile q)) z := by
    rw [profile_deriv]
    exact ((profile_hasDerivAt q z).const_mul (-q)).differentiableAt
  rw [conformal_conjugacy q z hf hf', profile_second]
  ring

/-- Euclidean three-momentum with the standard no-2π Fourier convention. -/
def momentumNorm (p : Fin 3 → ℝ) : ℝ := Real.sqrt (p 0^2+p 1^2+p 2^2)

theorem momentumNorm_sq (p : Fin 3 → ℝ) :
    (momentumNorm p)^2 = p 0^2+p 1^2+p 2^2 := Real.sq_sqrt (by positivity)

theorem profile_decay {q : ℝ} (hq : 0 < q) :
    Tendsto (profile q) atTop (𝓝 0) := by
  have hz : Tendsto (fun z : ℝ => q*z) atTop atTop := tendsto_id.const_mul_atTop hq
  change Tendsto (fun z : ℝ => Real.exp (-q*z)) atTop (𝓝 0)
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hz

/-- Exact plane-wave source/response. `profile` is the smooth extension of
φ/z to z=0. The inward radial derivative there is −|p| (outward sign is +).
This is a one-mode result; no unjustified Fourier integral or source
functional is introduced. -/
theorem conformal_mode_dictionary (p : Fin 3 → ℝ) :
    (∀ z : ℝ, 0 < z → radialKG (-2) (momentumNorm p)
      (fun t => t * profile (momentumNorm p) t) z = 0) ∧
    profile (momentumNorm p) 0 = 1 ∧
    deriv (profile (momentumNorm p)) 0 = -(momentumNorm p) ∧
    (deriv (profile (momentumNorm p)) 0)^2 = p 0^2+p 1^2+p 2^2 := by
  have hv (q : ℝ) : profile q 0 = 1 := by simp [profile]
  have hd (q : ℝ) : deriv (profile q) 0 = -q := by rw [profile_deriv]; simp [hv]
  refine ⟨fun z _ => conformal_mode_solves _ z, hv _, hd _, ?_⟩
  rw [hd, neg_sq, momentumNorm_sq]

-- The next two steps show the response is forced, not just exhibited.
private theorem amp_conserved (a : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hode : ∀ x : ℝ, 0 < x → deriv (deriv u) x = a^2*u x)
    {z : ℝ} (hz : 0 ≤ z) :
    (deriv u z + a*u z) * profile a z = deriv u 0 + a*u 0 := by
  let F := fun t : ℝ => (deriv u t + a*u t) * profile a t
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    have h := ((hdu t).hasDerivAt.add ((hu t).hasDerivAt.const_mul a)).mul
      (profile_hasDerivAt a t)
    apply h.congr_deriv
    change (deriv (deriv u) t + a*deriv u t) * profile a t +
      (deriv u t + a*u t) * (-a*profile a t) = 0
    rw [hode t ht]
    ring
  have hc : Continuous F := by
    have hp : Differentiable ℝ (profile a) := fun t => (profile_hasDerivAt a t).differentiableAt
    exact (hdu.continuous.add (continuous_const.mul hu.continuous)).mul hp.continuous
  have hflat : F z = F 0 := by
    rcases hz.eq_or_lt with hh | hh
    · rw [hh]
    · obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0)
        hh hc.continuousOn (fun t ht => hF t ht.1)
      have he' : F z - F 0 = 0 := by
        have : (F z - F 0) / (z-0) = 0 := he.symm
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · linarith
      linarith
  simpa [F, profile] using hflat

/-- At nonzero momentum regularity selects a unique rescaled solution on
the half-line. The ODE is assumed only on z>0; u and its derivative have
differentiable extensions so their boundary traces are unambiguous. No
decay assumption on u' is needed. -/
theorem regular_response_unique {q : ℝ} (hq : 0 < q) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hode : ∀ z : ℝ, 0 < z → deriv (deriv u) z = q^2*u z)
    (hinf : Tendsto u atTop (𝓝 0)) :
    deriv u 0 = -q*u 0 ∧ ∀ z : ℝ, 0 ≤ z → u z = u 0 * profile q z := by
  have hm : ∀ x : ℝ, 0 < x → deriv (deriv u) x = (-q)^2*u x := by
    intro x hx
    simpa using hode x hx
  have hident (z : ℝ) (hz : 0 ≤ z) :
      2*q*u z * profile q z + (deriv u 0-q*u 0)*(profile q z)^2 =
        deriv u 0 + q*u 0 := by
    have ha := amp_conserved q hu hdu hode hz
    have hb := amp_conserved (-q) hu hdu hm hz
    have he : profile (-q) z * profile q z = 1 := by
      unfold profile
      rw [← Real.exp_add]
      convert Real.exp_zero using 2; ring
    have hb' : (deriv u z-q*u z) * profile q z =
        (deriv u 0-q*u 0)*(profile q z)^2 := by
      calc
        _ = ((deriv u z+ -q*u z)*profile (-q) z)*(profile q z)^2 := by
          calc
            _ = (deriv u z-q*u z) * (profile (-q) z * profile q z) * profile q z := by rw [he, mul_one]
            _ = _ := by ring
        _ = _ := by rw [hb]; ring
    linarith only [ha, hb', show
      2*q*u z*profile q z+(deriv u z-q*u z)*profile q z =
      (deriv u z+q*u z)*profile q z by ring]
  have hv := profile_decay hq
  have hlim : Tendsto (fun z : ℝ => 2*q*u z * profile q z +
      (deriv u 0-q*u 0)*(profile q z)^2) atTop (𝓝 0) := by
    simpa using (((hinf.const_mul (2*q)).mul hv).add ((hv.pow 2).const_mul (deriv u 0-q*u 0)))
  have heq : (fun z : ℝ => 2*q*u z * profile q z +
      (deriv u 0-q*u 0)*(profile q z)^2) =ᶠ[atTop] fun _ => deriv u 0 + q*u 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] using hident
  have ha : deriv u 0 + q*u 0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  have hres : deriv u 0 = -q*u 0 := by linarith
  refine ⟨hres, ?_⟩
  intro z hz
  have hid := hident z hz
  have hvz : 0 < profile q z := Real.exp_pos _
  have hz' : (2*q*profile q z)*(u z-u 0*profile q z) = 0 := by
    rw [hres] at hid
    linarith only [hid, show (2*q*profile q z)*(u z-u 0*profile q z) =
      2*q*u z*profile q z+(-q*u 0-q*u 0)*(profile q z)^2 by ring,
      show -q*u 0+q*u 0 = 0 by ring]
  have hpos : 0 < 2*q*profile q z := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hpos.ne')

/-- The boundary normal derivative is uniquely determined by the *bulk*
KG equation plus regularity, with no a priori slope or formula for u. -/
theorem boundary_response_forced {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hbulk : ∀ z : ℝ, 0 < z →
      radialKG (-2) (momentumNorm p) (fun t => t*u t) z = 0)
    (hinf : Tendsto u atTop (𝓝 0)) :
    deriv u 0 = -momentumNorm p * u 0 ∧
      ∀ z : ℝ, 0 ≤ z → u z = u 0 * profile (momentumNorm p) z := by
  apply regular_response_unique hp hu hdu _ hinf
  intro z hz
  have hb := hbulk z hz
  rw [conformal_conjugacy _ _ hu (hdu z)] at hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hz.ne'))

/-- Two-term UV expansion stated as a one-sided limit of the bulk field
itself. Both coefficients are read from any regular KG solution, not
prescribed independently. -/
theorem conformal_boundary_coefficients {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hbulk : ∀ z : ℝ, 0 < z →
      radialKG (-2) (momentumNorm p) (fun t => t*u t) z = 0)
    (hinf : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun z : ℝ => (z*u z - z*u 0)/z^2) (𝓝[>] 0)
      (𝓝 (-(momentumNorm p)*u 0)) := by
  obtain ⟨hd, _⟩ := boundary_response_forced hp hu hdu hbulk hinf
  have h := (hu 0).hasDerivAt.tendsto_slope_zero_right
  rw [hd] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := (show 0 < z from hz).ne'
  simp only [zero_add, smul_eq_mul]
  field_simp

#print axioms conformal_boundary_coefficients
#print axioms regular_response_unique
#print axioms boundary_response_forced

#print axioms radialKG_power
#print axioms indicial_limit
#print axioms zero_mode_power_iff
#print axioms dimensions_iff
#print axioms bf_iff_real_indicial_root
#print axioms locallyNormalizable_iff
#print axioms slow_normalizable_iff
#print axioms fast_normalizable
#print axioms conformal_conjugacy
#print axioms profile_hasDerivAt
#print axioms profile_deriv
#print axioms profile_second
#print axioms conformal_mode_solves
#print axioms momentumNorm_sq
#print axioms profile_decay
#print axioms conformal_mode_dictionary

end
end AdS4CFT3.Scalar
