import AdS4CFT3.ThermalHairJacobiOnShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A conserved *coupled* static two-variation current

The scalar Wronskian alone is not generally conserved between two
different variations of a hairy black hole. Their nonzero variation
charges source the Jacobi equation. The missing contribution is fixed
by the linearized lapse constraint: if J_i are the conserved mass
charges and w_i=δ_iφ, z_i=δ_iχ, set

    t_i = z_i+2γ rφ′ w_i.
    Ω = γ D r² F (w₁ w₂′−w₂ w₁′) − J₂ t₁ + J₁ t₂.

Then Ω is constant on the entire connected exterior. This is the static,
homogeneous coupled radial reciprocity identity. No claim is made here
about a full dynamical or covariant gravitational symplectic current.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- Gravitational work variable paired with the mass integration
constant. Its derivative has no derivative of the varied scalar. -/
def qBFConjugateLapse (γ : ℝ) (φ z w : ℝ → ℝ) (r : ℝ) : ℝ :=
  z r+2*γ*qBFHairSlope φ r*w r

def qBFStaticTwoCurrent (γ J1 J2 : ℝ) (D F φ z1 z2 w1 w2 : ℝ → ℝ) (r : ℝ) : ℝ :=
  γ*qBFPhysicalPairFlux D F w1 w2 r - J2*qBFConjugateLapse γ φ z1 w1 r +
    J1*qBFConjugateLapse γ φ z2 w2 r

lemma qBFConjugateLapse_jet {R r γ : ℝ} {D F φ v1 v2 m z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1)
    (T : QBFJacobiTangent R γ D F φ v1 v2 m z w) (P : R<r) :
    HasDerivAt (qBFConjugateLapse γ φ z w) (2*γ*deriv (qBFHairSlope φ) r*w r) r := by
  apply ((T.lapse r P).fun_add (((A.slope_diff P).hasDerivAt.const_mul (2*γ)).fun_mul
    (T.scalar r P).hasDerivAt)).congr_deriv
  unfold qBFJacobiLapseLoad
  simp only [qBFHairSlope]
  ring

/-- Exact source imbalance in the scalar part before its gravitational
correction. This is nonzero in general even for two static perturbations
of the same background, because J need not vanish. -/
theorem bf_charged_scalar_wronskian_jet {R γ r J1 J2 : ℝ}
    {D F φ v2 w1 w2 : ℝ → ℝ} (P : R<r)
    (T : QBFLoadedMode R D F (qBFJacobiLoad γ J1 D F φ v2 w1) w1)
    (S : QBFLoadedMode R D F (qBFJacobiLoad γ J2 D F φ v2 w2) w2) :
    HasDerivAt (qBFPhysicalPairFlux D F w1 w2)
      (2*deriv (qBFHairSlope φ) r*(J2*w1 r-J1*w2 r)) r := by
  apply (bf_loaded_green_jet P T S).congr_deriv
  unfold qBFJacobiLoad
  ring

/-- All two-variation metric terms cancel after using the linearized
lapse constraints. No division by γ, φ′ or the horizon lapse enters. -/
theorem bf_static_two_current_jet {R γ r J1 J2 : ℝ} {D F φ v1 v2 m1 m2 z1 z2 w1 w2 : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (P : R<r)
    (T : QBFJacobiTangent R γ D F φ v1 v2 m1 z1 w1)
    (S : QBFJacobiTangent R γ D F φ v1 v2 m2 z2 w2)
    (H : ∀ x, R<x → qBFJacobiCurrent γ D F φ m1 w1 x=J1)
    (K : ∀ x, R<x → qBFJacobiCurrent γ D F φ m2 w2 x=J2) :
    HasDerivAt (qBFStaticTwoCurrent γ J1 J2 D F φ z1 z2 w1 w2) 0 r := by
  have C := bf_charged_scalar_wronskian_jet P
    (bf_static_einstein_scalar_reduce A T H) (bf_static_einstein_scalar_reduce A S K)
  apply (((C.const_mul γ).fun_sub ((qBFConjugateLapse_jet A T P).const_mul J2)).fun_add
    ((qBFConjugateLapse_jet A S P).const_mul J1)).congr_deriv
  ring

theorem bf_static_two_current_constant {R γ J1 J2 : ℝ} {D F φ v1 v2 m1 m2 z1 z2 w1 w2 : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1)
    (T : QBFJacobiTangent R γ D F φ v1 v2 m1 z1 w1)
    (S : QBFJacobiTangent R γ D F φ v1 v2 m2 z2 w2)
    (H : ∀ x, R<x → qBFJacobiCurrent γ D F φ m1 w1 x=J1)
    (K : ∀ x, R<x → qBFJacobiCurrent γ D F φ m2 w2 x=J2) :
    ∃ J, ∀ r, R<r → qBFStaticTwoCurrent γ J1 J2 D F φ z1 z2 w1 w2 r=J := by
  have E := fun r (p : R<r) => bf_static_two_current_jet A p T S H K
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p => (E r p).differentiableAt.differentiableWithinAt) (fun r p => (E r p).deriv)

/-- Shifting the lapse origin changes Ω by a single constant; no
radial flux or endpoint difference depends on that gauge convention. -/
theorem bf_static_two_current_lapse_gauge (γ J1 J2 c1 c2 : ℝ) (D F φ z1 z2 w1 w2 : ℝ → ℝ) (r : ℝ) :
    qBFStaticTwoCurrent γ J1 J2 D F φ (fun x => z1 x+c1) (fun x => z2 x+c2) w1 w2 r =
      qBFStaticTwoCurrent γ J1 J2 D F φ z1 z2 w1 w2 r-J2*c1+J1*c2 := by
  unfold qBFStaticTwoCurrent qBFConjugateLapse
  ring

lemma qBF_log_over_source_power {μ : ℝ} (M : 0<μ) :
    Tendsto (fun r => qCutScaleLog μ r/r^(3/2:ℝ)) atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<3/2)).tendsto_div_nhds_zero
  have K := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/2))
  apply (show Tendsto (fun r : ℝ => Real.log r/r^(3/2:ℝ)-Real.log μ*(r^(3/2:ℝ))⁻¹)
      atTop (𝓝 0) by simpa only [Pi.div_def,Function.comp_apply,mul_zero,sub_zero] using (H.sub (K.const_mul (Real.log μ)))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  unfold qCutScaleLog
  rw [Real.log_div P.ne' M.ne',sub_div,div_eq_mul_inv (Real.log μ)]

/-- The unscaled physical perturbation decays, although X grows like a
logarithm. -/
lemma QBFScalarTraceAt.field_vanish {μ : ℝ} {φ : ℝ → ℝ} {z : QBFTrace} (M : 0<μ)
    (Z : QBFScalarTraceAt μ φ z) : Tendsto φ atTop (𝓝 0) := by
  have X := qBFTrace_normalized M Z.response
  have J := X.mul (qBF_log_over_source_power M)
  apply (show Tendsto (fun r => (qBFScaledX φ r/qCutScaleLog μ r)*
    (qCutScaleLog μ r/r^(3/2:ℝ))) atTop (𝓝 0) by simpa only [mul_zero] using J).congr'
  filter_upwards [(qBFLog_toTop M).eventually (eventually_ne_atTop 0),
    eventually_gt_atTop (0:ℝ)] with r L P
  unfold qBFScaledX
  field_simp [L,(Real.rpow_pos_of_pos P (3/2:ℝ)).ne']

/-- r φ′ itself vanishes at the BF boundary. This rules out a spurious
finite gravitational term in Ω when the boundary lapse is fixed. -/
lemma QBFScalarTraceAt.slopefield_vanish {μ : ℝ} {φ : ℝ → ℝ} {z : QBFTrace} (M : 0<μ)
    (Z : QBFScalarTraceAt μ φ z) : Tendsto (qBFHairSlope φ) atTop (𝓝 0) := by
  have K := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/2))
  have H := ((Z.slope_limit M).mul K).sub ((Z.field_vanish M).const_mul (3/2:ℝ))
  apply (show Tendsto (fun r => qBFScaledY φ r*(r^(3/2:ℝ))⁻¹-(3/2)*φ r) atTop
    (𝓝 0) by simpa only [Function.comp_apply,mul_zero,sub_zero] using H).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  unfold qBFScaledY qBFScaledX qBFHairSlope
  field_simp [(Real.rpow_pos_of_pos P (3/2:ℝ)).ne']; ring

lemma qBFConjugateLapse_limit {ι : Type*} {l : Filter ι} {x : ι → ℝ} {γ zH hH wH : ℝ}
    {φ z w : ℝ → ℝ} (T : Tendsto (z ∘ x) l (𝓝 zH))
    (H : Tendsto (qBFHairSlope φ ∘ x) l (𝓝 hH)) (W : Tendsto (w ∘ x) l (𝓝 wH)) :
    Tendsto (qBFConjugateLapse γ φ z w ∘ x) l (𝓝 (zH+2*γ*hH*wH)) := by
  change Tendsto (fun i => z (x i)+2*γ*qBFHairSlope φ (x i)*w (x i)) _ _
  exact T.add ((H.const_mul (2*γ)).mul W)

/-- At infinity the *coupled* current reads the same scalar source–
response two-form when the common boundary lapse normalization is not
varied; otherwise the lapse work is displayed explicitly. -/
theorem bf_coupled_reciprocity_uv {μ γ J1 J2 dInf x1 x2 : ℝ}
    {D F φ z1 z2 w1 w2 : ℝ → ℝ} {v a b : QBFTrace} (M : 0<μ)
    (VD : Tendsto D atTop (𝓝 dInf)) (VF : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (Z : QBFScalarTraceAt μ φ v) (A : QBFScalarTraceAt μ w1 a) (B : QBFScalarTraceAt μ w2 b)
    (H : Tendsto z1 atTop (𝓝 x1)) (K : Tendsto z2 atTop (𝓝 x2)) :
    Tendsto (qBFStaticTwoCurrent γ J1 J2 D F φ z1 z2 w1 w2) atTop
      (𝓝 (γ*(dInf*a.pair b)-J2*x1+J1*x2)) := by
  have P := bf_physical_pair_flux_limit M VD VF A B
  have C : Tendsto (qBFConjugateLapse γ φ z1 w1) atTop (𝓝 x1) := by
    change Tendsto (fun r => z1 r+2*γ*qBFHairSlope φ r*w1 r) _ _
    simpa only [mul_zero,add_zero] using H.add (((Z.slopefield_vanish M).const_mul (2*γ)).mul
      (A.field_vanish M))
  have E : Tendsto (qBFConjugateLapse γ φ z2 w2) atTop (𝓝 x2) := by
    change Tendsto (fun r => z2 r+2*γ*qBFHairSlope φ r*w2 r) _ _
    simpa only [mul_zero,add_zero] using K.add (((Z.slopefield_vanish M).const_mul (2*γ)).mul
      (B.field_vanish M))
  change Tendsto (fun r => γ*qBFPhysicalPairFlux D F w1 w2 r -
    J2*qBFConjugateLapse γ φ z1 w1 r+J1*qBFConjugateLapse γ φ z2 w2 r) _ _
  exact ((P.const_mul γ).sub (C.const_mul J2)).add (E.const_mul J1)

#print axioms bf_static_two_current_constant
#print axioms bf_coupled_reciprocity_uv
end
end AdS4CFT3.Scalar.Thermal
