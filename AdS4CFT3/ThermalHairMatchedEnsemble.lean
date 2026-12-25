import AdS4CFT3.ThermalHairGaugeFirstLaw

/-!
# Comparing the true hairy and bald saddles at the same temperature

The exact fixed-κ branch is not isothermal as the amplitude changes. To
compare Helmholtz energies one must move the bald horizon as well.
These identities impose the same physical Euclidean temperature for both
saddles, at every amplitude, before any expansion. They also exhibit
which finite BF terms cancel subtraction-scale dependence.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qMatchedVacuumR (g γ s : ℝ) : ℝ := qHorizonRoot 3 (qFixedTau g γ s)

def qMatchedTemperature (g γ a : ℝ) : ℝ := qFixedTau g γ (a^2)/(4*Real.pi)

def qBaldSaddleFree (γ τ r : ℝ) : ℝ := qVacMass r/γ-τ*r^2/(4*γ)

def qFixedSaddleE (μ g γ a : ℝ) : ℝ :=
  qHairMixedEnergy μ γ (qTR g γ) id (fun _ => qCritical μ) (qTY g γ) a

def qFixedSaddleGap (μ g γ a : ℝ) : ℝ :=
  qFixedSaddleE μ g γ a - qMatchedTemperature g γ a*qHairEntropy γ (qTR g γ) a
    - qBaldSaddleFree γ (qFixedTau g γ (a^2)) (qMatchedVacuumR g γ (a^2))

lemma qMatchedVacuumR_pos (g γ s : ℝ) : 0<qMatchedVacuumR g γ s := qHorizonRoot_pos (by norm_num)

lemma qMatchedVacuumR_law (g γ s : ℝ) :
    3*qMatchedVacuumR g γ s-1/qMatchedVacuumR g γ s=qFixedTau g γ s :=
  qHorizonRoot_law (by norm_num)

/-- Both physical temperatures coincide, including the horizon lapse
factor on the hairy saddle. Dividing a compact radius by 4π would not
give this equality. -/
lemma qMatchedTemperature_actual (g γ a : ℝ) :
    qHairLocalT g γ (qTR g γ) id (qTY g γ) a=qMatchedTemperature g γ a := by
  let y := qFixedY g γ (a^2)
  have K : qAreaTemperature g γ (qFixedR g γ (a^2)) (qFixedField g γ a)=qFixedTau g γ (a^2) := by
    unfold qAreaTemperature qFixedField
    rw [qHair_hlapse γ a y,qFixedTau,show 2*γ*qPotential g (qHairField a y.1 1)=
      2*(γ*qPotential g (qHairField a y.1 1)) by ring,qHair_hpotential g γ a y,mul_assoc (2:ℝ) (a^2)]
    rfl
  exact congrArg (fun z : ℝ => z/(4*Real.pi)) K

lemma qMatchedVacuumR_zero (g γ : ℝ) : qMatchedVacuumR g γ 0=1 := by
  norm_num [qMatchedVacuumR,qFixedTau_zero,qHorizonRoot]

/-- The bald response is obtained by differentiating the actual
positive horizon root with respect to normalized conical temperature. -/
lemma qBaldRoot_critical_jet : HasDerivAt (qHorizonRoot 3) (1/4:ℝ) 2 := by
  have I := hasDerivAt_id' (2:ℝ)
  have D := ((I.fun_pow 2).add_const (4*3)).sqrt (by norm_num)
  apply ((I.fun_add D).div_const (2*3)).congr_deriv; norm_num

lemma qMatchedVacuumR_jet (g γ : ℝ) :
    HasDerivAt (qMatchedVacuumR g γ) (-(qThermalSteep g γ)/4) 0 := by
  apply (qBaldRoot_critical_jet.comp_of_eq 0 (fixed_thermal_tangent g γ).hasDerivAt
    (qFixedTau_zero g γ).symm).congr_deriv
  ring

/-- Entropy difference comes from the splitting of the two *measured*
horizon radii. Its leading coefficient is fixed by shape reciprocity. -/
lemma qMatched_radius_splitting (g γ : ℝ) :
    HasDerivAt (fun s => qFixedR g γ s-qMatchedVacuumR g γ s)
      (-(qTemperatureCoeff γ)/4) 0 := by
  apply ((qFixedR_strict g γ).hasDerivAt.fun_sub (qMatchedVacuumR_jet g γ)).congr_deriv
  linarith only [qThermal_steep_identity g γ]

/-- Off-shell vacuum canonical potential at an arbitrary positive
radius compared to its own thermal extremum. This is a finite identity,
not a truncated expansion around R=1. -/
lemma qBaldFree_exact_remainder {γ τ h v : ℝ} (Y : γ≠0) (N : v≠0) (T : 3*v-1/v=τ) :
    qBaldSaddleFree γ τ h-qBaldSaddleFree γ τ v=
      (h-v)^2*(2*h+v+1/v)/(4*γ) := by
  rw [←T]; unfold qBaldSaddleFree qVacMass; field_simp [Y,N] <;> ring

/-- Exact cancellation of the scale-dependent terms in the mixed
energy of the fixed-κ family. The constrained mass remainder contributes
at order a⁴; no unspecified higher-order functions are introduced. -/
theorem qFixedSaddleE_split {μ : ℝ} (M : 0<μ) (g γ a : ℝ) :
    let s := a^2
    let r := qFixedR g γ s
    qFixedSaddleE μ g γ a=qVacMass r/γ+
      r^3*a^4*(qEvUV (qFixedY g γ s).2/γ+qFixedP g γ s/2) := by
  let r := qFixedR g γ (a^2)
  have P : 0<r := Real.exp_pos _
  have W := qBFPowerSquare P
  have B : Real.log r=a^2*qFixedP g γ (a^2) := Real.log_exp _
  change qVacMass r/γ+r^3*(a^4*qEvUV (qFixedY g γ (a^2)).2/γ+
    ((Real.log (r/μ)-3*Real.log 2)/2)*a^2)+
    (3*Real.log 2+Real.log μ)*(r^(3/2:ℝ)*a)^2/2 = _
  rw [Real.log_div P.ne' M.ne',B,mul_pow,W]
  change _=qVacMass r/γ+r^3*a^4*(qEvUV (qFixedY g γ (a^2)).2/γ+qFixedP g γ (a^2)/2)
  ring

/-- Decomposition of the true equal-temperature Helmholtz gap into
an exact positive vacuum mismatch penalty and the finite matter
contribution. This formula is independent of the auxiliary scale μ. -/
theorem qFixedSaddleGap_factor {μ γ : ℝ} (M : 0<μ) (Y : γ≠0) (g a : ℝ) :
    let s := a^2
    let h := qFixedR g γ s
    let v := qMatchedVacuumR g γ s
    qFixedSaddleGap μ g γ a =
      (h-v)^2*(2*h+v+1/v)/(4*γ)+h^3*a^4*(qEvUV (qFixedY g γ s).2/γ+qFixedP g γ s/2) := by
  let s := a^2
  let h := qFixedR g γ s
  let v := qMatchedVacuumR g γ s
  let τ := qFixedTau g γ s
  have B := qBaldFree_exact_remainder (h:=h) Y (qMatchedVacuumR_pos g γ s).ne' (qMatchedVacuumR_law g γ s)
  change qBaldSaddleFree γ τ h-qBaldSaddleFree γ τ v=_ at B
  unfold qFixedSaddleGap
  rw [qFixedSaddleE_split M]
  dsimp only
  change qVacMass h/γ+h^3*a^4*(qEvUV (qFixedY g γ s).2/γ+qFixedP g γ s/2)-
    (τ/(4*Real.pi))*(Real.pi*h^2/γ)-qBaldSaddleFree γ τ v=_
  have S : (τ/(4*Real.pi))*(Real.pi*h^2/γ)=τ*h^2/(4*γ) := by
    field_simp [Real.pi_ne_zero,Y]
  rw [S]
  unfold qBaldSaddleFree at B ⊢
  linear_combination B

/-- Changing the BF subtraction scale changes both branch couplings by
the correct logarithmic shift; the entire finite on-shell comparison,
not just the leading coefficient, is invariant. -/
theorem qFixedSaddleGap_scale_invariant {μ ν γ : ℝ} (M : 0<μ) (N : 0<ν) (Y : γ≠0)
    (g a : ℝ) : qFixedSaddleGap μ g γ a=qFixedSaddleGap ν g γ a := by
  rw [qFixedSaddleGap_factor M Y,qFixedSaddleGap_factor N Y]

#print axioms qMatched_radius_splitting
#print axioms qFixedSaddleGap_factor
#print axioms qFixedSaddleGap_scale_invariant
end
end AdS4CFT3.Scalar.Thermal
