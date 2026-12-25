import AdS4CFT3.ThermalHairMatchedTransition

/-!
# Differential Helmholtz identity for the actual hairy energy

Asymptotic agreement of a free energy and area entropy does not imply
a relation between their derivatives away from the transition. The
finite-energy first law gives an exact nonzero-amplitude identity for
the two temperature-matched saddles. No differentiation of O(a⁴) or
exchange of cutoff differentiation with a limit is used here.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- The measured nonlinear temperature is genuinely C¹ in squared
amplitude. Strict differentiability just at the bifurcation point is
not the hypothesis used subsequently for a capacity limit. -/
theorem qMatchedTau_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qFixedTau g γ) 0 := by
  have W : ContDiffAt ℝ 1 (qFixedW g γ) 0 := contDiffAt_id.prodMk (qFixedY_C1 g γ)
  have S := qSection_smooth g γ (qFixedY g γ 0)
  have L : ContDiffAt ℝ 1 (qFixedL g γ) 0 := S.1.comp 0 W
  have V : ContDiffAt ℝ 1 (qFixedV g γ) 0 := S.2.1.comp 0 W
  have R := qFixedR_C1 g γ
  have E := ((contDiffAt_id.mul L).neg).exp
  apply E.mul
  have C : ContDiffAt ℝ 1 (fun x : ℝ => 3-2*x*qFixedV g γ x) 0 :=
    contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).mul V)
  exact (C.mul R).sub (contDiffAt_const.div R (by simp [qFixedR_zero]))

lemma qHorizonRoot_three_C1 (t : ℝ) : ContDiffAt ℝ 1 (qHorizonRoot 3) t := by
  unfold qHorizonRoot
  fun_prop (disch := positivity)

lemma qMatchedVacuumR_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qMatchedVacuumR g γ) 0 :=
  (qHorizonRoot_three_C1 _).comp 0 (qMatchedTau_C1 g γ)

lemma qMatchedTau_amplitude (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, DifferentiableAt ℝ (fun t => qFixedTau g γ (t^2)) a ∧
      DifferentiableAt ℝ (fun t => qMatchedVacuumR g γ (t^2)) a := by
  have Q := qSquare_at_zero
  filter_upwards [Q.eventually ((qMatchedTau_C1 g γ).eventually (by decide)),
    Q.eventually ((qMatchedVacuumR_C1 g γ).eventually (by decide))] with a T V
  change ContDiffAt ℝ 1 (qFixedTau g γ) (a^2) at T
  change ContDiffAt ℝ 1 (qMatchedVacuumR g γ) (a^2) at V
  have W : DifferentiableAt ℝ (fun t : ℝ => t^2) a := by fun_prop
  have X := (T.differentiableAt one_ne_zero).comp a W
  have Z := (V.differentiableAt one_ne_zero).comp a W
  exact ⟨X,Z⟩

/-- The bald saddle itself satisfies dF = −S dT, for any local curve
of matched temperature and radius. Its mass was not set by defining
an integral of T dS: it is the actual Schwarzschild horizon mass. -/
lemma qBaldFree_jet {γ b t' r' : ℝ} {t r : ℝ → ℝ} (Y : γ≠0) (N : r b≠0)
    (H : 3*r b-1/r b=t b) (T : HasDerivAt t t' b) (R : HasDerivAt r r' b) :
    HasDerivAt (fun x => qBaldSaddleFree γ (t x) (r x)) (-(r b)^2*t'/(4*γ)) b := by
  have M := (qVacMass_jet (r b)).comp b R
  apply ((M.div_const γ).fun_sub ((T.fun_mul (R.fun_pow 2)).div_const (4*γ))).congr_deriv
  rw [←H]; simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [Y,N] <;> ring

private lemma qHelmholtzDiff_rule {E S t v : ℝ → ℝ} {b γ : ℝ} (Y : γ≠0)
    (B : HasDerivAt (fun x => qBaldSaddleFree γ (t x) (v x))
      (-(v b)^2*deriv t b/(4*γ)) b)
    (H : DifferentiableAt ℝ S b) (T : DifferentiableAt ℝ t b)
    (J : HasDerivAt E (t b/(4*Real.pi)*deriv S b) b) :
    HasDerivAt (fun x => E x-(t x/(4*Real.pi))*S x-qBaldSaddleFree γ (t x) (v x))
      (-(S b-Real.pi*(v b)^2/γ)*deriv (fun x => t x/(4*Real.pi)) b) b := by
  have F := T.hasDerivAt.div_const (4*Real.pi)
  apply ((J.fun_sub (F.fun_mul H.hasDerivAt)).fun_sub B).congr_deriv
  rw [F.deriv]
  field_simp [Real.pi_ne_zero,Y] <;> ring

/-- Exact finite-amplitude thermodynamic differential on the true bulk
saddles. It remains valid at the symmetric point, where T'(a)=0.
The equality is stronger than equality of the leading two Taylor
coefficients and does not assert a nonzero temperature derivative. -/
theorem actual_matched_helmholtz_derivative {μ γ : ℝ} (M : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, HasDerivAt (qFixedSaddleGap μ g γ)
      (-qFixedSaddleEntropyGap g γ a*deriv (qMatchedTemperature g γ) a) a := by
  filter_upwards [physical_fixed_thermal_first_law M Y g,qThermal_path g γ,qMatchedTau_amplitude g γ]
    with a A P T
  let t := fun b : ℝ => qFixedTau g γ (b^2)
  let v := fun b : ℝ => qMatchedVacuumR g γ (b^2)
  let h := qHairEntropy γ (qTR g γ)
  have H : DifferentiableAt ℝ h a := (qHairEntropy_jet P.1.rd).differentiableAt
  have E : HasDerivAt (qFixedSaddleE μ g γ) (t a/(4*Real.pi)*deriv h a) a := by
    rw [qMatchedTemperature_actual] at A; exact A
  have V : HasDerivAt v (deriv v a) a := T.2.hasDerivAt
  have K : HasDerivAt t (deriv t a) a := T.1.hasDerivAt
  exact qHelmholtzDiff_rule Y (qBaldFree_jet Y (qMatchedVacuumR_pos g γ (a^2)).ne'
    (qMatchedVacuumR_law g γ (a^2)) K V) H K.differentiableAt E

/-- If physical temperature is a valid local coordinate at the
amplitude in question, the actual Helmholtz slope is precisely the
negative independently measured horizon-area entropy difference. -/
theorem actual_matched_helmholtz_slope {μ γ : ℝ} (M : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, deriv (qMatchedTemperature g γ) a≠0 →
      deriv (qFixedSaddleGap μ g γ) a/deriv (qMatchedTemperature g γ) a=
        -qFixedSaddleEntropyGap g γ a := by
  filter_upwards [actual_matched_helmholtz_derivative M Y g] with a V N
  rw [V.deriv,mul_div_cancel_right₀ _ N]

#print axioms actual_matched_helmholtz_derivative
#print axioms actual_matched_helmholtz_slope
end
end AdS4CFT3.Scalar.Thermal
