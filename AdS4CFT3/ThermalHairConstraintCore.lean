import AdS4CFT3.ThermalHairCutoffAnalytic
/-!
# Local BF Einstein constraint and regulated energy dilation

This module assumes only the areal mass constraint at the point under
consideration. It derives the *derivative of the physical cutoff energy*
for an arbitrary logarithmic coefficient c, not just an algebraic formula
for a proposed variation. No use is made of the Klein–Gordon equation in
this local identity. With the standard BF falloffs it singles out the
inverse-log coefficient that suppresses the otherwise finite dilation
anomaly for every nonzero source.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFScaledX (φ : ℝ → ℝ) (r : ℝ) : ℝ := r^(3/2:ℝ)*φ r

def qBFScaledY (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  3*qBFScaledX φ r/2 + r*r^(3/2:ℝ)*deriv φ r

def qBFPotential (g x : ℝ) : ℝ := -(9/8)*x^2+(g/4)*x^4

def qBFMassDensity (g γ : ℝ) (F φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  γ*r^2*(F r*(deriv φ r)^2/2+qBFPotential g (φ r))

def qBFCutCoeff (c μ r : ℝ) : ℝ := 3/4-c/(2*qCutScaleLog μ r)

def qBFLocalEnergy (c μ γ : ℝ) (m φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  m r/γ+qBFCutCoeff c μ r*(qBFScaledX φ r)^2

lemma qBFPowerSquare {r : ℝ} (P : 0 < r) : (r^(3/2:ℝ))^2 = r^3 := by
  rw [←Real.rpow_mul_natCast P.le]; norm_num

lemma qBFScaledX_jet {r : ℝ} {φ : ℝ → ℝ} (P : 0 < r) (D : DifferentiableAt ℝ φ r) :
    HasDerivAt (qBFScaledX φ) (qBFScaledY φ r/r) r := by
  apply ((Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (Or.inl P.ne')).fun_mul
    D.hasDerivAt).congr_deriv
  have H : r^(3/2-1:ℝ)*r = r^(3/2:ℝ) := by
    rw [←Real.rpow_add_one P.ne']; norm_num
  unfold qBFScaledY qBFScaledX
  field_simp [P.ne']
  linear_combination (norm := ring_nf) 3*(φ r)*H

lemma qCutScaleLog_jet {μ r : ℝ} (U : 0 < μ) (P : 0 < r) :
    HasDerivAt (qCutScaleLog μ) (1/r) r := by
  apply ((Real.hasDerivAt_log (div_pos P U).ne').comp r
    ((hasDerivAt_id' r).div_const μ)).congr_deriv
  field_simp [U.ne',P.ne']

lemma qBFCutCoeff_jet {μ r : ℝ} (c : ℝ) (U : 0 < μ) (P : 0 < r)
    (L : qCutScaleLog μ r ≠ 0) :
    HasDerivAt (qBFCutCoeff c μ) (c/(2*r*(qCutScaleLog μ r)^2)) r := by
  apply (((hasDerivAt_const r c).fun_div ((qCutScaleLog_jet U P).const_mul 2)
    (mul_ne_zero (by norm_num) L)).const_sub (3/4:ℝ)).congr_deriv
  field_simp [P.ne',L] <;> ring

lemma qBFMassDensity_scaled {r : ℝ} (g : ℝ) (P : 0 < r) (φ F : ℝ → ℝ) :
    r^3 * (F r*(deriv φ r)^2/2+qBFPotential g (φ r)) =
      F r/r^2*(qBFScaledY φ r-3*qBFScaledX φ r/2)^2/2 -
        9*(qBFScaledX φ r)^2/8 + g*(qBFScaledX φ r)^4/(4*r^3) := by
  let p := r^(3/2:ℝ)
  have E : p^2=r^3 := qBFPowerSquare P
  have T : p^4=(r^3)^2 := by rw [←E]; ring
  change r^3*(F r*(deriv φ r)^2/2+(-(9/8)*(φ r)^2+g/4*(φ r)^4)) =
    F r/r^2*(3*(p*φ r)/2+r*p*deriv φ r - 3*(p*φ r)/2)^2/2-
    9*(p*φ r)^2/8+g*(p*φ r)^4/(4*r^3)
  rw [show 3*(p*φ r)/2+r*p*deriv φ r-3*(p*φ r)/2 = r*p*deriv φ r by ring]
  simp only [mul_pow,E,T]
  field_simp [P.ne'] <;> ring

/-- The nonlinear radial Ward identity with the subtraction coefficient
left free. At the physical BF mass the remaining finite part of this
family of identities detects a mistuned logarithmic counterterm. -/
theorem bf_constraint_cut_energy_jet {g γ μ r : ℝ} (c : ℝ) {F m φ : ℝ → ℝ}
    (P : 0 < r) (Y : γ ≠ 0) (V : 0 < μ) (L : qCutScaleLog μ r ≠ 0)
    (D : DifferentiableAt ℝ φ r)
    (E : HasDerivAt m (qBFMassDensity g γ F φ r) r) :
    HasDerivAt (qBFLocalEnergy c μ γ m φ)
      (qCutDilationC c g r (F r/r^2) (qCutScaleLog μ r) (qBFScaledX φ r) (qBFScaledY φ r)/r) r := by
  let X := qBFScaledX φ r
  let Z := qBFScaledY φ r
  let l := qCutScaleLog μ r
  let Q := F r/r^2
  have C := qBFCutCoeff_jet c V P L
  have D' := qBFScaledX_jet P D
  apply ((E.div_const γ).fun_add (C.fun_mul (D'.fun_pow 2))).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have S := qBFMassDensity_scaled g P φ F
  change r^3*(F r*(deriv φ r)^2/2+qBFPotential g (φ r)) =
    Q*(Z-3*X/2)^2/2-9*X^2/8+g*X^4/(4*r^3) at S
  apply (eq_div_iff P.ne').mpr
  change (γ*r^2*(_+_)/γ+(c/(2*r*l^2)*X^2+
      (3/4-c/(2*l))*(2*X*(Z/r)))) * r =
    Q*(Z-3*X/2)^2/2-9*X^2/8+g*X^4/(4*r^3)+
    c*X^2/(2*l^2)+(3/2-c/l)*X*Z
  rw [←S]
  field_simp [Y,P.ne',show l ≠ 0 from L] <;> ring

/-- Charge seen by an infinitesimal fractional displacement of the
physical UV cutoff. All field-theoretic inputs are either the radial
Einstein constraint or physical BF boundary asymptotics. No nonzero
amplitude is needed for the equality of the limit. -/
theorem bf_constraint_dilational_anomaly {g γ μ α β : ℝ} (c : ℝ) {F m φ : ℝ → ℝ}
    (Y : γ ≠ 0) (V : 0 < μ)
    (EO : ∀ᶠ r in atTop, DifferentiableAt ℝ φ r ∧
      HasDerivAt m (qBFMassDensity g γ F φ r) r)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (Z : Tendsto (fun r => qCutScaleLog μ r*(qBFScaledY φ r-α)) atTop (𝓝 0))
    (G : Tendsto (fun r => (F r/r^2-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => r*deriv (qBFLocalEnergy c μ γ m φ) r) atTop (𝓝 ((1-c)*α^2/2)) := by
  have H := qCutDilationC_limit (g:=g) c V B Z G
  have T : Tendsto (qCutScaleLog μ) atTop atTop := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const V)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), EO, T.eventually (eventually_ne_atTop 0)] with r p e n
  rw [(bf_constraint_cut_energy_jet c p Y V n e.1 e.2).deriv]
  field_simp [p.ne']

/-- Nonzero sources determine the physical coefficient c=1 uniquely by
absence of logarithmic dilation drift. Source-free configurations do
not constrain c in this way. -/
theorem bf_constraint_dilation_free_iff {g γ μ α β : ℝ} (c : ℝ) {F m φ : ℝ → ℝ}
    (Y : γ ≠ 0) (V : 0 < μ) (A : α ≠ 0)
    (EO : ∀ᶠ r in atTop, DifferentiableAt ℝ φ r ∧ HasDerivAt m (qBFMassDensity g γ F φ r) r)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (Z : Tendsto (fun r => qCutScaleLog μ r*(qBFScaledY φ r-α)) atTop (𝓝 0))
    (G : Tendsto (fun r => (F r/r^2-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => r*deriv (qBFLocalEnergy c μ γ m φ) r) atTop (𝓝 0) ↔ c=1 := by
  have H := bf_constraint_dilational_anomaly c Y V EO B Z G
  constructor
  · intro K
    have E := tendsto_nhds_unique H K
    have z : (1-c)*α^2=0 := by linarith
    have q := (mul_eq_zero.mp z).resolve_right (pow_ne_zero 2 A)
    linarith
  · rintro rfl; simpa using H

#print axioms bf_constraint_cut_energy_jet
#print axioms bf_constraint_dilation_free_iff
end
end AdS4CFT3.Scalar.Thermal
