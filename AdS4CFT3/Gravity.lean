import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static AdS₄ vacuum disk: a sharp radial area calibration

In the spatial Poincaré slice `L²/z² (dz² + dr² + r² dθ²)`, write `u(z)=r(z)²`.
Dividing out the transverse factor `2πL²`, the radial area integrand is
`sqrt((u')² + 4u)/(2z²)`. The square-radius representation is regular at the
hemisphere tip, where `dr/dz` need not be finite. A calibration potential gives a lower
bound simultaneously for arbitrary admissible profiles and arbitrary tip heights.
The known exact area alone is not new; see Open Math Agents PR 235151.
This is a classical geometric calculation in the specified graph classes;
it assumes neither a quantum duality nor a boundary entropy formula.
-/

noncomputable section
open Set MeasureTheory
namespace AdS4CFT3.Gravity

/-- Reduced area integrand, per unit `2π L²`. Arguments: height, squared radius,
and derivative of squared radius. -/
def areaDensity (z u p : ℝ) : ℝ := Real.sqrt (p ^ 2 + 4 * u) / (2 * z ^ 2)

/-- Pullback of the calibration on a radial graph. -/
def fluxDensity (z u p : ℝ) : ℝ :=
  (2*u - z*p) / (2 * z ^ 2 * Real.sqrt (z ^ 2 + u))

/-- Potential for the flux density in radial coordinates. -/
def potential (z u : ℝ) : ℝ := -(Real.sqrt (z ^ 2 + u) / z)

/-- A Cauchy--Schwarz deficit in factorized form, including its rigidity term. -/
theorem calibration_defect (z u p : ℝ) :
    (z ^ 2 + u) * (p ^ 2 + 4*u) - (2*u-z*p)^2 = u * (p+2*z)^2 := by ring

private theorem fluxNumerator_le (z u p : ℝ) (hu : 0 ≤ u) :
    2*u-z*p ≤ Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u) := by
  have hA : 0 ≤ p^2+4*u := by positivity
  have hB : 0 ≤ z^2+u := by positivity
  have hs : (Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u))^2 =
      (z^2+u)*(p^2+4*u) := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, mul_comm]
  have hle : (2*u-z*p)^2 ≤ (Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u))^2 := by
    rw [hs]
    linarith [calibration_defect z u p, mul_nonneg hu (sq_nonneg (p+2*z))]
  have hn : 0 ≤ Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u) := by positivity
  by_contra! hg
  have hp := mul_pos (sub_pos.mpr hg)
      (show 0 < 2*u-z*p + (Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u)) by linarith)
  nlinarith

/-- The pointwise calibration bound holds for every allowed tangent, not just
for a solution of the Euler--Lagrange equation. -/
theorem flux_le_density (z u p : ℝ) (hz : 0 < z) (hu : 0 ≤ u) :
    fluxDensity z u p ≤ areaDensity z u p := by
  have hv : 0 < Real.sqrt (z^2+u) := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < 2*z^2 := by positivity
  unfold fluxDensity areaDensity
  rw [div_le_div_iff₀ (mul_pos hd hv) hd]
  nlinarith only [mul_le_mul_of_nonneg_right (fluxNumerator_le z u p hu) hd.le]

/-- Away from the axis the hemispherical slope is the unique saturating tangent. -/
theorem flux_eq_density_iff (z u p : ℝ) (hz : 0 < z) (hu : 0 < u) :
    fluxDensity z u p = areaDensity z u p ↔ p = -2*z := by
  have hv : 0 < Real.sqrt (z^2+u) := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < 2*z^2 := by positivity
  have hA : 0 ≤ p^2+4*u := by positivity
  have hB : 0 ≤ z^2+u := by positivity
  have hdv : 2*z^2 * Real.sqrt (z^2+u) ≠ 0 := (mul_pos hd hv).ne'
  unfold fluxDensity areaDensity
  rw [div_eq_div_iff hdv hd.ne']
  constructor
  · intro h
    have he : 2*u-z*p = Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u) := by
      apply (mul_right_cancel₀ hd.ne')
      calc
        _ = _ := h
        _ = _ := by ring
    have hs := congrArg (fun t : ℝ => t^2) he
    change (2*u-z*p)^2 = (Real.sqrt (p^2+4*u)*Real.sqrt (z^2+u))^2 at hs
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at hs
    have hzero : u * (p+2*z)^2 = 0 := by nlinarith only [calibration_defect z u p, hs]
    rcases mul_eq_zero.mp hzero with e | e
    · exact (hu.ne' e).elim
    · nlinarith [sq_eq_zero_iff.mp e]
  · rintro rfl
    have hrad : (-2*z)^2+4*u = (2*Real.sqrt (z^2+u))^2 := by
      rw [show (2*Real.sqrt (z^2+u))^2=4*(Real.sqrt (z^2+u))^2 by ring, Real.sq_sqrt hB]; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    nlinarith only [Real.sq_sqrt hB, congrArg (fun t : ℝ => (2*z^2)*t) (Real.sq_sqrt hB)]

/-- The calibration is exact along every differentiable profile. -/
theorem hasDerivAt_potential {u : ℝ → ℝ} {z p : ℝ}
    (hz : 0 < z) (hu : 0 ≤ u z) (hp : HasDerivAt u p z) :
    HasDerivAt (fun x => potential x (u x)) (fluxDensity z (u z) p) z := by
  have hq : 0 < z^2+u z := by positivity
  have hs : 0 < Real.sqrt (z^2+u z) := Real.sqrt_pos.2 hq
  have hd : HasDerivAt (fun x : ℝ => x^2+u x) (2*z+p) z := by
    simpa using (((hasDerivAt_id z).fun_pow 2).fun_add hp)
  have hh := (((hd.sqrt hq.ne').fun_div (hasDerivAt_id z) hz.ne').fun_neg)
  convert hh using 1 <;> try rfl
  unfold fluxDensity
  dsimp
  field_simp [hz.ne', hs.ne']
  nlinarith [Real.sq_sqrt hq.le]

/-- Area functional for a rotational graph; `p` is the derivative of its
squared radius (imposed by the comparison theorem below). -/
def radialArea (L a b : ℝ) (u p : ℝ → ℝ) : ℝ :=
  2*Real.pi*L^2 * ∫ z in a..b, areaDensity z (u z) (p z)

/-- Sharp comparison with arbitrary tip height `b` and the same regulated rim
`u(a)=R²-a²`. Both the potential's FTC and the pointwise estimate are supplied
by the preceding results, not assumed of the competitor. -/
theorem radialArea_lower {L R a b : ℝ} {u p : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hrim : u a = R^2-a^2) (htip : u b = 0)
    (hu : ∀ z ∈ Icc a b, 0 ≤ u z)
    (hD : ∀ z ∈ Icc a b, HasDerivAt u (p z) z)
    (hp : ContinuousOn p (Icc a b)) :
    2*Real.pi*L^2 * (R/a-1) ≤ radialArea L a b u p := by
  have hz : ∀ z ∈ Icc a b, 0 < z := fun z h => lt_of_lt_of_le ha h.1
  have hrad : ∀ z ∈ Icc a b, 0 < z^2+u z := fun z h =>
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (hz z h)) (hu z h)
  have hc : ContinuousOn u (Icc a b) := fun z h => (hD z h).continuousAt.continuousWithinAt
  have hden : ∀ z ∈ Icc a b, 2*z^2 ≠ 0 := fun z h => by have := hz z h; positivity
  have hfden : ∀ z ∈ Icc a b, 2*z^2 * Real.sqrt (z^2+u z) ≠ 0 :=
    fun z h => mul_ne_zero (hden z h) (Real.sqrt_pos.2 (hrad z h)).ne'
  have hcf : ContinuousOn (fun z => fluxDensity z (u z) (p z)) (Icc a b) := by
    unfold fluxDensity
    exact ((continuousOn_const.mul hc).sub (continuousOn_id.mul hp)).div
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
        (((continuousOn_id.pow 2).add hc).sqrt)) hfden
  have hca : ContinuousOn (fun z => areaDensity z (u z) (p z)) (Icc a b) := by
    unfold areaDensity
    exact (((hp.pow 2).add (continuousOn_const.mul hc)).sqrt).div
      (continuousOn_const.mul (continuousOn_id.pow 2)) hden
  rw [← uIcc_of_le hab] at hcf hca
  have hi := hcf.intervalIntegrable (μ := volume)
  have hj := hca.intervalIntegrable (μ := volume)
  have hFTC : (∫ z in a..b, fluxDensity z (u z) (p z)) =
      potential b (u b) - potential a (u a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hab]
    exact fun z h => hasDerivAt_potential (hz z h) (hu z h) (hD z h)
  have hlo := intervalIntegral.integral_mono_on hab hi hj
    (fun z h => flux_le_density z (u z) (p z) (hz z h) (hu z h))
  rw [hFTC] at hlo
  have hb := lt_of_lt_of_le ha hab
  have e1 : potential b (u b) = -1 := by
    simp [potential, htip, Real.sqrt_sq hb.le, hb.ne']
  have e2 : potential a (u a) = -(R/a) := by
    unfold potential
    rw [hrim, show a^2+(R^2-a^2)=R^2 by ring, Real.sqrt_sq hR]
  rw [e1,e2] at hlo
  unfold radialArea
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Hemispherical squared radius. -/
def hemisphere (R z : ℝ) : ℝ := R^2-z^2

/-- No series expansion: the cutoff hemisphere's area is exact. -/
theorem hemisphere_area (L R a : ℝ) (ha : 0 < a) (haR : a ≤ R) :
    radialArea L a R (hemisphere R) (fun z => -2*z) =
    2*Real.pi*L^2 * (R/a-1) := by
  have hR := lt_of_lt_of_le ha haR
  have hz : ∀ z ∈ Icc a R, 0 < z := fun z h => lt_of_lt_of_le ha h.1
  have hi : IntervalIntegrable (fun z : ℝ => R / z^2) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le haR]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun z h => pow_ne_zero 2 (hz z h).ne')
  have hFTC : (∫ z in a..R, R / z^2) = -(R/R) - (-(R/a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le haR]
    intro z h
    have hh := (((hasDerivAt_const z R).fun_div (hasDerivAt_id z) (hz z h).ne').fun_neg)
    convert hh using 1 <;> try rfl
    · dsimp; ring
  have hag : (fun z : ℝ => areaDensity z (hemisphere R z) (-2*z)) =
      (fun z : ℝ => R / z^2) := by
    funext z
    unfold areaDensity hemisphere
    rw [show (-2*z)^2+4*(R^2-z^2)=(2*R)^2 by ring, Real.sqrt_sq (by positivity)]
    by_cases h : z=0
    · simp [h]
    · field_simp [h]
  unfold radialArea
  rw [show (∫ z in a..R, areaDensity z (hemisphere R z) ((fun z => -2*z) z)) =
    (∫ z in a..R, R / z^2) from congrArg (fun f : ℝ → ℝ => ∫ z in a..R, f z) hag, hFTC,
    div_self hR.ne']
  ring

/-- The regulated hemisphere attains the lower bound against all stated
radial graph competitors; `b` may differ from the hemispherical tip `R`. -/
theorem hemisphere_minimizes {L R a b : ℝ} {u p : ℝ → ℝ}
    (ha : 0 < a) (haR : a ≤ R) (hab : a ≤ b)
    (hrim : u a = R^2-a^2) (htip : u b = 0)
    (hu : ∀ z ∈ Icc a b, 0 ≤ u z)
    (hD : ∀ z ∈ Icc a b, HasDerivAt u (p z) z)
    (hp : ContinuousOn p (Icc a b)) :
    radialArea L a R (hemisphere R) (fun z => -2*z) ≤ radialArea L a b u p := by
  rw [hemisphere_area L R a ha haR]
  exact radialArea_lower ha hab (ha.le.trans haR) hrim htip hu hD hp

/-- If the physical RT identification is supplied, the finite part after the
usual perimeter divergence is `-π L²/(2G)`. This is conditional on the physical
entropy equality, not a proof of AdS/CFT. -/
theorem finite_entropy_of_RT {S G L R a : ℝ} (ha : 0 < a) (haR : a ≤ R) (hG : 0 < G)
    (hRT : S = radialArea L a R (hemisphere R) (fun z => -2*z) / (4*G)) :
    S - (Real.pi*L^2/(2*G))*(R/a) = -(Real.pi*L^2/(2*G)) := by
  rw [hRT, hemisphere_area L R a ha haR]
  field_simp [hG.ne', ha.ne']; ring

#print axioms calibration_defect
#print axioms flux_le_density
#print axioms flux_eq_density_iff
#print axioms hasDerivAt_potential
#print axioms radialArea_lower
#print axioms hemisphere_area
#print axioms hemisphere_minimizes
#print axioms finite_entropy_of_RT

/-! ## Non-axisymmetric disk graphs

For an arbitrary single-valued positive height `h(r,θ)`, the hyperbolic area
density in polar coordinates is `√(r²(1+hᵣ²)+hθ²)/h²` per unit `L²`.
This includes the angular-gradient contribution; spherical or axial symmetry is not imposed.
-/

/-- The (unsigned) graph area determinant includes the angular gradient `q`. -/
def graphDensity (r h p q : ℝ) : ℝ :=
  Real.sqrt (r^2*(1+p^2)+q^2)/h^2

def graphFlux (r h p : ℝ) : ℝ :=
  r*(h-r*p)/(h^2*Real.sqrt (r^2+h^2))

def graphPotential (r h : ℝ) : ℝ := Real.sqrt (r^2+h^2)/h

/-- Non-axisymmetric calibration defect; the angular term makes an independent
nonnegative contribution and forces angular constancy when the bound saturates. -/
theorem graph_defect (r h p q : ℝ) :
    (r^2+h^2)*(r^2*(1+p^2)+q^2) - (r*(h-r*p))^2 =
      r^2*(r+h*p)^2+(r^2+h^2)*q^2 := by ring

theorem graph_flux_le (r h p q : ℝ) (hh : 0 < h) :
    graphFlux r h p ≤ graphDensity r h p q := by
  have hA : 0 ≤ r^2*(1+p^2)+q^2 := by positivity
  have hB : 0 < r^2+h^2 := by positivity
  have hv : 0 < Real.sqrt (r^2+h^2) := Real.sqrt_pos.2 hB
  have hsq : (Real.sqrt (r^2*(1+p^2)+q^2) * Real.sqrt (r^2+h^2))^2 =
      (r^2+h^2)*(r^2*(1+p^2)+q^2) := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB.le, mul_comm]
  have hc : (r*(h-r*p))^2 ≤ (Real.sqrt (r^2*(1+p^2)+q^2) * Real.sqrt (r^2+h^2))^2 := by
    rw [hsq]
    linarith only [graph_defect r h p q, mul_nonneg (sq_nonneg r) (sq_nonneg (r+h*p)),
      mul_nonneg hB.le (sq_nonneg q)]
  have hd : r*(h-r*p) ≤ Real.sqrt (r^2*(1+p^2)+q^2) * Real.sqrt (r^2+h^2) := by
    have hn : 0 ≤ Real.sqrt (r^2*(1+p^2)+q^2)*Real.sqrt (r^2+h^2) := by positivity
    by_contra! hf
    have hx := mul_pos (sub_pos.mpr hf) (show 0 < r*(h-r*p) +
      Real.sqrt (r^2*(1+p^2)+q^2)*Real.sqrt (r^2+h^2) by linarith)
    nlinarith only [hx,hc]
  unfold graphFlux graphDensity
  have hh2 : 0 < h^2 := by positivity
  rw [div_le_div_iff₀ (mul_pos hh2 hv) hh2]
  nlinarith only [mul_le_mul_of_nonneg_right hd hh2.le]

/-- Exactness is a derivative computation; `graphFlux` is *not* defined as the
derivative, which would obscure the content of the comparison. -/
theorem hasDerivAt_graphPotential {f : ℝ → ℝ} {r p : ℝ}
    (hf : 0 < f r) (hd : HasDerivAt f p r) :
    HasDerivAt (fun x => graphPotential x (f x)) (graphFlux r (f r) p) r := by
  have hB : 0 < r^2+(f r)^2 := by positivity
  have hv := Real.sqrt_pos.2 hB
  have hh : HasDerivAt (fun x : ℝ => x^2+(f x)^2) (2*r+2*(f r)*p) r := by
    simpa using (((hasDerivAt_id r).fun_pow 2).fun_add (hd.fun_pow 2))
  have h0 := (hh.sqrt hB.ne').fun_div hd hf.ne'
  convert h0 using 1 <;> try rfl
  unfold graphFlux
  field_simp [hf.ne', hv.ne']
  rw [Real.sq_sqrt hB.le]; ring

/-- Raywise comparison for disk graphs. The third function is any continuous
angular-gradient data; the estimate remains true without restrictions on its sign. -/
theorem graph_ray_lower {ρ ε : ℝ} {f p q : ℝ → ℝ}
    (hr : 0 ≤ ρ) (hrim : f ρ = ε)
    (hf : ∀ r ∈ Icc 0 ρ, 0 < f r)
    (hD : ∀ r ∈ Icc 0 ρ, HasDerivAt f (p r) r)
    (hp : ContinuousOn p (Icc 0 ρ)) (hq : ContinuousOn q (Icc 0 ρ)) :
    Real.sqrt (ρ^2+ε^2)/ε - 1 ≤
      ∫ r in 0..ρ, graphDensity r (f r) (p r) (q r) := by
  have hC : ContinuousOn f (Icc 0 ρ) := fun r h => (hD r h).continuousAt.continuousWithinAt
  have hb : ∀ r ∈ Icc 0 ρ, 0 < r^2+(f r)^2 := fun r h => by have := hf r h; positivity
  have hf2 : ∀ r ∈ Icc 0 ρ, (f r)^2 ≠ 0 := fun r h => pow_ne_zero 2 (hf r h).ne'
  have hv : ∀ r ∈ Icc 0 ρ, (f r)^2 * Real.sqrt (r^2+(f r)^2) ≠ 0 := fun r h =>
    mul_ne_zero (hf2 r h) (Real.sqrt_pos.2 (hb r h)).ne'
  have hF : ContinuousOn (fun r => graphFlux r (f r) (p r)) (Icc 0 ρ) := by
    unfold graphFlux
    exact (continuousOn_id.mul (hC.sub (continuousOn_id.mul hp))).div
      ((hC.pow 2).mul (((continuousOn_id.pow 2).add (hC.pow 2)).sqrt)) hv
  have hA : ContinuousOn (fun r => graphDensity r (f r) (p r) (q r)) (Icc 0 ρ) := by
    unfold graphDensity
    exact ((((continuousOn_id.pow 2).mul (continuousOn_const.add (hp.pow 2))).add
      (hq.pow 2)).sqrt).div (hC.pow 2) hf2
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr hF
  have hj := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr hA
  have hFTC : (∫ r in 0..ρ, graphFlux r (f r) (p r)) =
      graphPotential ρ (f ρ) - graphPotential 0 (f 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hr]
    exact fun r h => hasDerivAt_graphPotential (hf r h) (hD r h)
  have hlo := intervalIntegral.integral_mono_on hr hi hj
    (fun r h => graph_flux_le r (f r) (p r) (q r) (hf r h))
  have h0 := hf 0 (left_mem_Icc.mpr hr)
  rw [hFTC] at hlo
  simpa [graphPotential, hrim, Real.sqrt_sq h0.le, h0.ne'] using hlo

/-- Coordinate definition of the complete area of a polar graph. Morphisms of
the ambient metric and parametric surfaces are not taken as axioms. -/
def polarArea (L ρ : ℝ) (height : ℝ → ℝ → ℝ) : ℝ :=
  L^2 * ∫ θ in (0:ℝ)..2*Real.pi, ∫ r in 0..ρ,
    graphDensity r (height θ r) (deriv (height θ) r) (deriv (fun t => height t r) θ)

/-- General graphical competitors need not have rotational symmetry.
Radial and angular gradients are the actual derivatives of the same height.
Integrability in angle is explicit so Lean's zero convention for non-integrable
functions cannot make the result vacuous. -/
theorem polarArea_lower {L ρ ε : ℝ} {h : ℝ → ℝ → ℝ} (hr : 0 ≤ ρ)
    (hrim : ∀ θ ∈ Icc 0 (2*Real.pi), h θ ρ = ε)
    (hpos : ∀ θ ∈ Icc 0 (2*Real.pi), ∀ r ∈ Icc 0 ρ, 0 < h θ r)
    (hd : ∀ θ ∈ Icc 0 (2*Real.pi), ∀ r ∈ Icc 0 ρ, DifferentiableAt ℝ (h θ) r)
    (_hθ : ∀ θ ∈ Icc 0 (2*Real.pi), ∀ r ∈ Icc 0 ρ,
      DifferentiableAt ℝ (fun t => h t r) θ)
    (hp : ∀ θ ∈ Icc 0 (2*Real.pi), ContinuousOn (deriv (h θ)) (Icc 0 ρ))
    (hq : ∀ θ ∈ Icc 0 (2*Real.pi), ContinuousOn (fun r => deriv (fun t => h t r) θ) (Icc 0 ρ))
    (hi : IntervalIntegrable (fun θ => ∫ r in 0..ρ,
      graphDensity r (h θ r) (deriv (h θ) r) (deriv (fun t => h t r) θ))
      volume 0 (2*Real.pi)) :
    2*Real.pi*L^2 * (Real.sqrt (ρ^2+ε^2)/ε - 1) ≤ polarArea L ρ h := by
  have hθ0 : 0 ≤ 2*Real.pi := by positivity
  have hlo := intervalIntegral.integral_mono_on hθ0
    (intervalIntegrable_const (c := Real.sqrt (ρ^2+ε^2)/ε-1)) hi
    (fun θ hθ => graph_ray_lower hr (hrim θ hθ) (hpos θ hθ)
      (fun r hh => (hd θ hθ r hh).hasDerivAt) (hp θ hθ) (hq θ hθ))
  rw [intervalIntegral.integral_const] at hlo
  simp only [sub_zero, smul_eq_mul] at hlo
  unfold polarArea
  calc
    2*Real.pi*L^2 * _ = L^2 * (2*Real.pi * (Real.sqrt (ρ^2+ε^2)/ε - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (sq_nonneg L)

#print axioms graph_defect
#print axioms graph_flux_le
#print axioms hasDerivAt_graphPotential
#print axioms graph_ray_lower
#print axioms polarArea_lower


/-- Full graph tangents agreeing with the hemisphere achieve equality;
the center `r=0` is allowed. -/
theorem graph_tangent_saturates (r h : ℝ) (hr : 0 ≤ r) (hh : 0 < h) :
    graphFlux r h (-r/h) = graphDensity r h (-r/h) 0 := by
  have hB : 0 < r^2+h^2 := by positivity
  have hv := Real.sqrt_pos.2 hB
  have hA : 0 ≤ r^2*(1+(-r/h)^2)+(0:ℝ)^2 := by positivity
  have ht : r+h*(-r/h)=0 := by field_simp; ring
  have hd := graph_defect r h (-r/h) 0
  rw [ht] at hd
  have hs : (r*(h-r*(-r/h)))^2 =
      (Real.sqrt (r^2*(1+(-r/h)^2)+(0:ℝ)^2) * Real.sqrt (r^2+h^2))^2 := by
    conv_rhs => rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB.le, mul_comm]
    simpa using (sub_eq_zero.mp (by simpa using hd :
      (r^2+h^2)*(r^2*(1+(-r/h)^2)+(0:ℝ)^2) - (r*(h-r*(-r/h)))^2=0)).symm
  have hnp : -r/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hh.le
  have hn : 0 ≤ r*(h-r*(-r/h)) :=
    mul_nonneg hr (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr hnp).trans hh.le))
  have he := congrArg Real.sqrt hs
  simp only [Real.sqrt_sq hn, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hv.le)] at he
  unfold graphFlux graphDensity
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hh.ne') hv.ne') (pow_ne_zero 2 hh.ne')]
  nlinarith only [congrArg (fun t : ℝ => t * h^2) he]

/-- Positive-height coordinate representation of the Poincaré hemisphere. -/
def heightHemisphere (R r : ℝ) : ℝ := Real.sqrt (R^2-r^2)

/-- The proper radial derivative on the regulated disk. -/
theorem hasDerivAt_heightHemisphere {R r : ℝ} (hs : 0 < R^2-r^2) :
    HasDerivAt (heightHemisphere R) (-r/heightHemisphere R r) r := by
  have hsq : HasDerivAt (fun t : ℝ => R^2-t^2) (-2*r) r := by
    simpa using (hasDerivAt_const r (R^2)).fun_sub ((hasDerivAt_id r).fun_pow 2)
  apply (hsq.sqrt hs.ne').congr_deriv
  unfold heightHemisphere
  field_simp

private theorem hemi_ray_exact {R ρ ε : ℝ} (he : 0 < ε) (hr : 0 ≤ ρ)
    (hsize : ρ^2+ε^2=R^2) :
    (∫ r in 0..ρ, graphDensity r (heightHemisphere R r) (deriv (heightHemisphere R) r) 0) =
      Real.sqrt (ρ^2+ε^2)/ε-1 := by
  have hd : ∀ r ∈ Icc 0 ρ, 0 < R^2-r^2 := fun r h => by
    have hs : r^2 ≤ ρ^2 := sq_le_sq' (by linarith [h.1]) h.2
    nlinarith only [hsize, hs, sq_pos_of_pos he]
  have hY : ∀ r ∈ Icc 0 ρ, 0 < heightHemisphere R r := fun r h => Real.sqrt_pos.2 (hd r h)
  have hD : ∀ r ∈ Icc 0 ρ, deriv (heightHemisphere R) r = -r/(heightHemisphere R r) :=
    fun r h => (hasDerivAt_heightHemisphere (hd r h)).deriv
  have hC : ContinuousOn (heightHemisphere R) (Icc 0 ρ) :=
    fun r h => (hasDerivAt_heightHemisphere (hd r h)).continuousAt.continuousWithinAt
  have hP : ContinuousOn (deriv (heightHemisphere R)) (Icc 0 ρ) := by
    apply ((continuousOn_id.neg).div hC (fun r h => (hY r h).ne')).congr
    exact hD
  have hA : ContinuousOn (fun r =>
      graphDensity r (heightHemisphere R r) (deriv (heightHemisphere R) r) 0) (Icc 0 ρ) := by
    unfold graphDensity
    exact ((((continuousOn_id.pow 2).mul (continuousOn_const.add (hP.pow 2))).add
      continuousOn_const).sqrt).div (hC.pow 2) (fun r h => pow_ne_zero 2 (hY r h).ne')
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr hA
  have hFTC : (∫ r in 0..ρ, graphDensity r (heightHemisphere R r)
      (deriv (heightHemisphere R) r) 0) =
      graphPotential ρ (heightHemisphere R ρ)-graphPotential 0 (heightHemisphere R 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hr]
    intro r h
    rw [hD r h, ← graph_tangent_saturates r (heightHemisphere R r) h.1 (hY r h)]
    exact hasDerivAt_graphPotential (hY r h) (hasDerivAt_heightHemisphere (hd r h))
  have h0 := hY 0 (left_mem_Icc.mpr hr)
  have hρ : heightHemisphere R ρ=ε := by
    unfold heightHemisphere
    rw [show R^2-ρ^2=ε^2 by linarith, Real.sqrt_sq he.le]
  rw [hFTC]
  simp [graphPotential, hρ, Real.sqrt_sq h0.le, h0.ne']

/-- Sharpness in the same graph chart as `polarArea_lower`:
there is a smooth minimizer even among non-rotational competitors. -/
theorem polarArea_hemisphere {L R ρ ε : ℝ} (he : 0 < ε) (hr : 0 ≤ ρ)
    (hsize : ρ^2+ε^2=R^2) :
    polarArea L ρ (fun _ => heightHemisphere R) =
      2*Real.pi*L^2 * (Real.sqrt (ρ^2+ε^2)/ε-1) := by
  unfold polarArea
  simp_rw [deriv_const, hemi_ray_exact he hr hsize, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

#print axioms graph_tangent_saturates
#print axioms hasDerivAt_heightHemisphere
#print axioms polarArea_hemisphere


/-! ## A second observable: Euclidean bulk action with spherical boundary
The on-shell action is computed independently of the disk calculation. This is Einstein
gravity, with outward unit normal and the minimal local counterterms `2/L + L Ric₍∂₎/2`.
We take the warped product and the unit round S³ area/curvature formulas as geometric input.
No quantum partition function or off-shell path integral is defined here.
-/

open Filter
open scoped Topology

/-- Radius of the S³ orbit at dimensionless hyperbolic radius η. -/
def orbitRadius (L η : ℝ) : ℝ := L * Real.sinh η

/-- Proper radial distance is `L dη`. -/
def normalD (L : ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ := deriv f η / L

/-- Unit round S³ has volume 2π². -/
def orbitVolume (L η : ℝ) : ℝ := 2*Real.pi^2*(orbitRadius L η)^3

/-- Scalar curvature formula for a 4D round-S³ warped product in proper radial gauge. -/
def warpedScalar (L η : ℝ) : ℝ :=
  -6*normalD L (normalD L (orbitRadius L)) η / orbitRadius L η +
    6*(1-(normalD L (orbitRadius L) η)^2)/(orbitRadius L η)^2

/-- Mean curvature of the outward-oriented cutoff sphere. -/
def orbitMeanCurvature (L η : ℝ) : ℝ := 3*normalD L (orbitRadius L) η/orbitRadius L η

/-- Intrinsic scalar curvature of the round 3-sphere at the cutoff. -/
def orbitScalar (L η : ℝ) : ℝ := 6/(orbitRadius L η)^2

theorem orbit_normal_derivative (L : ℝ) (hL : 0 < L) :
    normalD L (orbitRadius L) = Real.cosh := by
  funext η
  unfold normalD orbitRadius
  rw [((Real.hasDerivAt_sinh η).const_mul L).deriv]
  field_simp

/-- The smooth constant-scalar extension through the polar-coordinate origin. -/
theorem warpedScalar_eq (L η : ℝ) (hL : 0 < L) (hη : 0 < η) :
    warpedScalar L η = -12/L^2 := by
  have hS : 0 < Real.sinh η := Real.sinh_pos_iff.2 hη
  unfold warpedScalar
  rw [orbit_normal_derivative L hL]
  unfold normalD orbitRadius
  rw [(Real.hasDerivAt_cosh η).deriv]
  field_simp [hL.ne',hS.ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq η]

/-- EH term integrated on the ball. The scalar is the smooth extension in
`warpedScalar_eq`; Λ=−3/L² and the radial volume is L×orbitVolume. -/
def ballBulkAction (L G η : ℝ) : ℝ :=
  -1/(16*Real.pi*G) * ((-12/L^2)-2*(-3/L^2)) *
    (2*Real.pi^2*L^4) * ∫ t in (0:ℝ)..η, (Real.sinh t)^3

def ballGHAction (L G η : ℝ) : ℝ :=
  -(orbitVolume L η * orbitMeanCurvature L η)/(8*Real.pi*G)

def ballCtAction (L G η : ℝ) : ℝ :=
  orbitVolume L η * (2/L+L*orbitScalar L η/2)/(8*Real.pi*G)

def ballRegulatedAction (L G η : ℝ) : ℝ :=
  ballBulkAction L G η + ballGHAction L G η + ballCtAction L G η

theorem sinh_cube_integral (η : ℝ) :
    (∫ t in (0:ℝ)..η, (Real.sinh t)^3) =
       ((Real.cosh η)^3 - 3*Real.cosh η + 2)/3 := by
  let F : ℝ → ℝ := fun t => (Real.cosh t)^3/3 - Real.cosh t
  have hFTC : (∫ t in (0:ℝ)..η, (Real.sinh t)^3) = F η - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
        ((Real.continuous_sinh.pow 3).intervalIntegrable 0 η)
    intro x _
    have h := (((Real.hasDerivAt_cosh x).fun_pow 3).div_const 3).fun_sub (Real.hasDerivAt_cosh x)
    apply h.congr_deriv
    norm_num
    nlinarith only [congrArg (fun t : ℝ => t*Real.sinh x) (Real.cosh_sq_sub_sinh_sq x)]
  rw [hFTC]
  simp only [F, Real.cosh_zero, one_pow]
  ring

theorem ball_bulk_eval (L G η : ℝ) (hL : 0 < L) (hG : 0 < G) :
    ballBulkAction L G η = Real.pi*L^2/(4*G) *
      ((Real.cosh η)^3-3*Real.cosh η+2) := by
  unfold ballBulkAction
  rw [sinh_cube_integral]
  field_simp [hL.ne', hG.ne', Real.pi_ne_zero]
  ring

theorem ball_gh_eval (L G η : ℝ) (hL : 0 < L) (hG : 0 < G) (hη : 0 < η) :
    ballGHAction L G η = Real.pi*L^2/(4*G)*
      (-3*(Real.sinh η)^2*Real.cosh η) := by
  have hS := Real.sinh_pos_iff.2 hη
  unfold ballGHAction orbitVolume orbitMeanCurvature
  rw [orbit_normal_derivative L hL]
  unfold orbitRadius
  field_simp [hL.ne', hG.ne', Real.pi_ne_zero, hS.ne']
  ring

theorem ball_ct_eval (L G η : ℝ) (hL : 0 < L) (hG : 0 < G) (hη : 0 < η) :
    ballCtAction L G η = Real.pi*L^2/(4*G)*
      (2*(Real.sinh η)^3+3*Real.sinh η) := by
  have hS := Real.sinh_pos_iff.2 hη
  unfold ballCtAction orbitVolume orbitScalar orbitRadius
  field_simp [hL.ne', hG.ne', Real.pi_ne_zero, hS.ne']
  ring

/-- All power divergences cancel, and the exact regulator error is displayed. -/
theorem ballRegulatedAction_exact (L G η : ℝ) (hL : 0 < L) (hG : 0 < G) (hη : 0 < η) :
    ballRegulatedAction L G η = Real.pi*L^2/(2*G) -
      Real.pi*L^2/(8*G) * (3*Real.exp (-η)+(Real.exp (-η))^3) := by
  unfold ballRegulatedAction
  rw [ball_bulk_eval L G η hL hG, ball_gh_eval L G η hL hG hη, ball_ct_eval L G η hL hG hη,
    Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [hG.ne', Real.exp_ne_zero η]
  ring

theorem ball_action_limit (L G : ℝ) (hL : 0 < L) (hG : 0 < G) :
    Tendsto (ballRegulatedAction L G) atTop (𝓝 (Real.pi*L^2/(2*G))) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hε : Tendsto (fun η : ℝ => 3*Real.exp (-η)+(Real.exp (-η))^3) atTop (𝓝 0) := by
    simpa using (he.const_mul 3).add (he.pow 3)
  have hclosed : Tendsto (fun η : ℝ => Real.pi*L^2/(2*G) -
      Real.pi*L^2/(8*G) * (3*Real.exp (-η)+(Real.exp (-η))^3)) atTop
      (𝓝 (Real.pi*L^2/(2*G))) := by
    simpa using (hε.const_mul (Real.pi*L^2/(8*G))).const_sub (Real.pi*L^2/(2*G))
  apply hclosed.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  exact (ballRegulatedAction_exact L G η hL hG hη).symm

/-- Comparison of independently evaluated disk area and Euclidean ball action.
Only the interpretation of S as boundary entropy uses the explicit RT hypothesis.
No large-N SCFT partition function is assumed equal to the gravitational action. -/
theorem ball_action_eq_neg_disk_finite {S G L R a : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hG : 0 < G) (hL : 0 < L)
    (hRT : S = radialArea L a R (hemisphere R) (fun z => -2*z) / (4*G)) :
    Tendsto (ballRegulatedAction L G) atTop
       (𝓝 (-(S-(Real.pi*L^2/(2*G))*(R/a)))) := by
  rw [finite_entropy_of_RT ha haR hG hRT, neg_neg]
  exact ball_action_limit L G hL hG

#print axioms orbit_normal_derivative
#print axioms warpedScalar_eq
#print axioms sinh_cube_integral
#print axioms ball_bulk_eval
#print axioms ball_gh_eval
#print axioms ball_ct_eval
#print axioms ballRegulatedAction_exact
#print axioms ball_action_limit
#print axioms ball_action_eq_neg_disk_finite


/-! ## Classical M2 normalization: from a genuine S⁷ lens quotient to sphere action

The lens space is the orbit quotient of the unit sphere in the Euclidean (ℓ²)
complex four-space by the residual group ker(z↦zᵏ). Its quotient volume below
is the covering-normalized pushforward of the upstairs angular measure. The
identification of this measure with Riemannian volume is the usual finite-cover
convention; a theory of Riemannian covering maps is not being postulated in Lean.
-/

abbrev Transverse := EuclideanSpace ℂ (Fin 4)
abbrev SevenSphere := Metric.sphere (0 : Transverse) 1
abbrev HopfGroup (k : ℕ) := (powMonoidHom k : Circle →* Circle).ker

/-- The unit phases act diagonally and preserve the unit sphere. -/
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

abbrev Lens (k : ℕ) := Quotient (MulAction.orbitRel (HopfGroup k) SevenSphere)

def sphereAngular : Measure SevenSphere := (volume : Measure Transverse).toSphere

def lensMeasure (k : ℕ) : Measure (Lens k) :=
  (k : ENNReal)⁻¹ • Measure.map (Quotient.mk'' : SevenSphere → Lens k) sphereAngular

def unitLensVolume (k : ℕ) : ℝ := (lensMeasure k).real Set.univ

theorem sevenSphere_area : sphereAngular.real Set.univ = Real.pi^4/3 := by
  have hn : Module.finrank ℝ Transverse = 2*4 := by
    rw [show Module.finrank ℝ Transverse = 2*Module.finrank ℂ Transverse from
        finrank_real_of_complex Transverse]
    simp [Transverse]
  unfold sphereAngular
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 4) hn, hn]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^4/24)]
  ring

theorem unitLensVolume_eq (k : ℕ) (_hk : 0 < k) : unitLensVolume k = Real.pi^4 / (3*k) := by
  have hm : Measurable (Quotient.mk'' : SevenSphere → Lens k) := measurable_quotient_mk''
  unfold unitLensVolume lensMeasure
  simp only [measureReal_def, smul_apply, smul_eq_mul, Measure.map_apply hm
    MeasurableSet.univ, Set.preimage_univ, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← measureReal_def, sevenSphere_area]
  ring

/-- Newton coupling fixed by 16πG₁₁=(2π)⁸ℓₚ⁹. -/
def newton11 (ell : ℝ) : ℝ := 16*Real.pi^7*ell^9

/-- Retained zero mode of the Einstein action on a direct product. -/
def reducedNewton (ell R : ℝ) (k : ℕ) : ℝ :=
  newton11 ell/(R^7*unitLensVolume k)

/-- Radius/charge relation derived from the quantized *integrated* flux.
The orientation is chosen so the magnetic dual density on radius R is 6/R.
Higher-derivative gravitational charge shifts and torsion are not included. -/
theorem flux_radius_sixth {k N : ℕ} {R ell : ℝ} (hk : 0 < k) (_hR : 0 < R)
    (hflux : (6/R)*(R^7*unitLensVolume k) = (2*Real.pi*ell)^6 * N) :
    R^6 = 32*Real.pi^2*k*N*ell^6 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [unitLensVolume_eq k hk] at hflux
  field_simp [_hR.ne', hk'.ne'] at hflux
  nlinarith only [hflux]

theorem reducedNewton_pos {ell R : ℝ} {k : ℕ} (hEll : 0 < ell) (hR : 0 < R) (hk : 0 < k) :
    0 < reducedNewton ell R k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold reducedNewton newton11
  rw [unitLensVolume_eq k hk]
  positivity

/-- The positive classical saddle coefficient, not the exact finite-N ABJM
sphere partition function. -/
theorem m2_classical_coefficient {k N : ℕ} {R ell : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hEll : 0 < ell)
    (hflux : (6/R)*(R^7*unitLensVolume k) = (2*Real.pi*ell)^6 * N) :
    Real.pi*(R/2)^2/(2*reducedNewton ell R k) =
      (Real.pi/3)*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 ≤ (N:ℝ) := by positivity
  have h0 := flux_radius_sixth hk hR hflux
  have hA := congrArg (fun t : ℝ => t^3) h0
  have hF : Real.pi*(R/2)^2/(2*reducedNewton ell R k) =
      R^9/(384*Real.pi^2*(k:ℝ)*ell^9) := by
    unfold reducedNewton newton11
    rw [unitLensVolume_eq k hk]
    field_simp [hR.ne',hEll.ne',hk'.ne', Real.pi_ne_zero]
    ring
  rw [hF]
  have hs : (R^9/(384*Real.pi^2*(k:ℝ)*ell^9))^2 =
      ((Real.pi/3)*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3))^2 := by
    conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hEll.ne',hk'.ne',Real.pi_ne_zero]
    nlinarith only [hA]
  have hh := congrArg Real.sqrt hs
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ R^9/(384*Real.pi^2*(k:ℝ)*ell^9)),
    Real.sqrt_sq (by positivity : 0 ≤ (Real.pi/3)*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3))] using hh

/-- Leading M2 saddle prediction with all dimensions and constants fixed.
The independent CFT large-N limit is deliberately not an input or a conclusion. -/
theorem ball_action_m2 {k N : ℕ} {R ell : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hEll : 0 < ell)
    (hflux : (6/R)*(R^7*unitLensVolume k) = (2*Real.pi*ell)^6 * N) :
    Tendsto (ballRegulatedAction (R/2) (reducedNewton ell R k)) atTop
        (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3))) := by
  rw [← m2_classical_coefficient hk hR hEll hflux]
  exact ball_action_limit _ _ (by positivity) (reducedNewton_pos hEll hR hk)

#print axioms sevenSphere_area
#print axioms unitLensVolume_eq
#print axioms flux_radius_sixth
#print axioms m2_classical_coefficient
#print axioms ball_action_m2

end AdS4CFT3.Gravity
