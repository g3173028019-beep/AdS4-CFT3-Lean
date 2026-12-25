import AdS4CFT3.ThermalQuotientFirstActual
/-!
# The varied BF energy of the actual family

The mass and field in this file are the constraint-solved mass and physical
scalar evaluated at a *fixed areal radius*. In particular the parameter
derivative holds neither the compact coordinate nor the moving horizon
fixed. This is important: using the compact-coordinate derivative in the
counterterm misses a finite contribution to the physical source variation.

For a differentiable family of the free-radius integral solutions the UV
limit of the unmodified local mass derivative is J/γ − β dα. The local
finite-cutoff derivative is constructed explicitly below. On the
fixed-coupling family the boundary-energy derivative cancels the entire BF
work term. No interchange of an infinite-radius limit with a derivative
is assumed in these statements.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- BF source in the physical, not the horizon-normalized, radial chart. -/
def qFamilyAlpha (R a : ℝ → ℝ) (s : ℝ) : ℝ := qBFAlpha (R s) (a s)

/-- Finite coefficient accompanying the source in a scheme with log(r/μ). -/
def qFamilyBeta (R a : ℝ → ℝ) (y : ℝ → QSY) (μ s : ℝ) : ℝ :=
  qBFBeta (R s) μ (a s) (y s).1

lemma qFamilyAlpha_jet {b : ℝ} {R a : ℝ → ℝ}
    (D : DifferentiableAt ℝ R b) (A : 0 < R b) (E : DifferentiableAt ℝ a b) :
    HasDerivAt (qFamilyAlpha R a)
      (((3/2:ℝ)*(R b)^(3/2-1:ℝ)*deriv R b)*(a b)
          + qSourcePower (R b)*deriv a b) b :=
  (qSourcePower_param D.hasDerivAt A).fun_mul E.hasDerivAt

/-- The normalized fixed-areal scalar perturbation carries the derivative
of the physical logarithmic coefficient itself, including the horizon
dilatation. -/
theorem qHairPath_sourceDerivative {g γ b μ : ℝ} {R a c : ℝ → ℝ}
    {y : ℝ → QSY} (P : QHairPath g γ R a c y b) (U : 0 < μ) :
    Tendsto (fun r => qRadBF (qPDot (qWPV R a y) b) r / qRadLog μ r)
      atTop (𝓝 (deriv (qFamilyAlpha R a) b)) := by
  rw [(qFamilyAlpha_jet P.rd P.radius P.ad).deriv]
  exact actual_source_variation U P.rd.hasDerivAt P.radius P.ad.hasDerivAt
    (qRatioP_diff P.ad P.yd).hasDerivAt

/-- The source and metric estimates apply to the very same mass, lapse
and scalar that enter the conserved variational charge. -/
lemma qHairPath_uvGeometry {g γ b μ : ℝ} {R a c : ℝ → ℝ}
    {y : ℝ → QSY} (P : QHairPath g γ R a c y b) (U : 0 < μ) :
    Tendsto (qWPL γ R a y b) atTop (𝓝 0) ∧
    Tendsto (fun r => (qAF (qWPM g γ R a c y b) r / r^2 - 1)
      * (qRadLog μ r)^2) atTop (𝓝 0) := by
  obtain ⟨Y,T⟩ := P.eqn.self_of_nhds
  have H := qPhysical_metric_BF P.radius U g γ (a b) (c b) Y T
  dsimp only at H
  rw [T] at H
  exact H

/-- A genuinely variable mass parameter is differentiated at fixed r. -/
lemma qHairPath_fixedJet {g γ b r : ℝ} {R a c : ℝ → ℝ}
    {y : ℝ → QSY} (P : QHairPath g γ R a c y b) (B : R b < r) :
    DifferentiableAt ℝ (fun s => qWPM g γ R a c y s r) b ∧
    DifferentiableAt ℝ (fun s => qWPV R a y s r) b := by
  let u := qUAR (R b) r
  have U : u ∈ Ioo (0:ℝ) 1 := qUAR_mem P.radius B
  let W := qWindowAt U
  have X : u ∈ W.mid := qWindowAt_center U
  have D := qUAR_param P.rd.hasDerivAt P.radius (P.radius.trans B)
  obtain ⟨M, _⟩ := qRep_mass P W
  obtain ⟨F, _⟩ := qRep_scalar P W
  exact ⟨(qRep_move M D X (qPMC_jet g γ R a c y b U)).differentiableAt,
    (qRep_move F D X (qPVC_jet a y b ⟨U.1,U.2.le⟩)).differentiableAt⟩

/-- Inverse-log renormalization at a *physical* finite cutoff. At any
fixed r the coefficient of the quadratic local term is independent of
the family parameter. -/
def qFamilyCutEnergy (μ γ : ℝ) (M v : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  M s r / γ + (3/4 - 1 / (2*qRadLog μ r)) * (qRadBF (v s) r)^2

lemma qFamilyCutEnergy_jet {μ γ b r : ℝ} {M v : ℝ → ℝ → ℝ}
    (M' : DifferentiableAt ℝ (fun s => M s r) b)
    (v' : DifferentiableAt ℝ (fun s => v s r) b) :
    HasDerivAt (qFamilyCutEnergy μ γ M v r)
      (qVarMassCut μ γ (v b) (qPDot M b) (qPDot v b) r) b := by
  have V := v'.hasDerivAt.const_mul (r^(3/2:ℝ))
  have K := (M'.hasDerivAt.div_const γ).fun_add
    ((V.fun_pow 2).const_mul (3/4-1/(2*qRadLog μ r)))
  apply K.congr_deriv
  unfold qVarMassCut qPDot qRadBF
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  by_cases H : qRadLog μ r = 0
  · rw [H]; norm_num; ring
  · field_simp [H]; ring

/-- For any admissible exact branch, the derivative of the renormalized
cutoff energy tends to the conserved charge minus the scalar source work.
The derivative on the left is of a definite scalar function; it is not a
formal variation postulated independently of the solutions. -/
theorem actual_cut_derivative_at_infinity
    {g γ μ b J : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (U : 0 < μ) (Y : γ ≠ 0)
    (HC : ∀ r, R b < r →
      qFirstFlux γ (qWPM g γ R a c y b) (qWPL γ R a y b)
        (qWPV R a y b) (qPDot (qWPM g γ R a c y) b)
        (qPDot (qWPV R a y) b) r = J) :
    Tendsto (fun r => deriv
        (qFamilyCutEnergy μ γ (qWPM g γ R a c y) (qWPV R a y) r) b)
      atTop (𝓝 (J/γ - qFamilyBeta R a y μ b * deriv (qFamilyAlpha R a) b)) := by
  obtain ⟨C,G⟩ := qHairPath_uvGeometry P U
  obtain ⟨B,F⟩ := qPhysical_BF_data P.radius U (a b) (y b).1
  have H := first_mass_at_infinity U Y HC C B F (qHairPath_sourceDerivative P U) G
  apply H.congr'
  filter_upwards [eventually_gt_atTop (R b)] with r Hr
  obtain ⟨M',v'⟩ := qHairPath_fixedJet P Hr
  exact (qFamilyCutEnergy_jet (μ:=μ) (γ:=γ) M' v').deriv.symm

/-- The actual fixed-temperature-varied family satisfies the same mixed
condition at every amplitude. This is the *physical* trace, not the ratio
at a fixed compact cutoff. The identity also includes the bald endpoint
α=0 where division by α would be illegal. -/
theorem fixed_family_robin_coefficients {μ : ℝ} (U : 0 < μ) (g γ s : ℝ) :
    qFamilyBeta (qTR g γ) id (qTY g γ) μ s =
      qCritical μ * qFamilyAlpha (qTR g γ) id s := by
  let R := qFixedR g γ (s^2)
  let y := qFixedY g γ (s^2)
  have LR : Real.log R = s^2 * qFixedP g γ (s^2) := Real.log_exp _
  have Q : qEvaluate (qPSolve y.1) 0 = qFixedP g γ (s^2) :=
    qEvaluate_apply _ qUZero
  change R^(3/2:ℝ) * (s*(3*Real.log 2-Real.log (R/μ))+
    s^3*qEvaluate (qPSolve y.1) 0) = qCritical μ*(R^(3/2:ℝ)*s)
  rw [Real.log_div (show R ≠ 0 from (Real.exp_pos _).ne') U.ne', LR, Q]
  unfold qCritical
  ring

/-- Finite physical energy with a possibly varying mixed coupling. -/
def qMixedFamilyCut (μ γ : ℝ) (M v : ℝ → ℝ → ℝ)
    (κ α : ℝ → ℝ) (r s : ℝ) : ℝ :=
  qFamilyCutEnergy μ γ M v r s + κ s*(α s)^2/2

lemma qMixedFamilyCut_jet {μ γ b r : ℝ} {M v : ℝ → ℝ → ℝ} {κ α : ℝ → ℝ}
    (M' : DifferentiableAt ℝ (fun s => M s r) b)
    (v' : DifferentiableAt ℝ (fun s => v s r) b)
    (Hκ : DifferentiableAt ℝ κ b) (Hα : DifferentiableAt ℝ α b) :
    HasDerivAt (qMixedFamilyCut μ γ M v κ α r)
      (qVarMassCut μ γ (v b) (qPDot M b) (qPDot v b) r +
        κ b * α b * deriv α b + (α b)^2 * deriv κ b / 2) b := by
  have D := (qFamilyCutEnergy_jet (μ:=μ) (γ:=γ) M' v').fun_add
    ((Hκ.hasDerivAt.fun_mul (Hα.hasDerivAt.fun_pow 2)).div_const 2)
  apply D.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- General moving-κ law at infinity. The shift α² dκ/2 is derived from
the finite mixed boundary action rather than inserted as a new boundary
condition. No assumption that the thermodynamic derivative is a cutoff
limit enters. -/
theorem moving_robin_cut_derivative
    {g γ μ b J : ℝ} {R a c κ : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (U : 0 < μ) (Y : γ ≠ 0)
    (Dκ : DifferentiableAt ℝ κ b)
    (BC : qFamilyBeta R a y μ b = κ b*qFamilyAlpha R a b)
    (HC : ∀ r, R b < r →
      qFirstFlux γ (qWPM g γ R a c y b) (qWPL γ R a y b)
        (qWPV R a y b) (qPDot (qWPM g γ R a c y) b)
        (qPDot (qWPV R a y) b) r = J) :
    Tendsto (fun r => deriv (qMixedFamilyCut μ γ (qWPM g γ R a c y)
      (qWPV R a y) κ (qFamilyAlpha R a) r) b)
      atTop (𝓝 (J/γ + (qFamilyAlpha R a b)^2*deriv κ b/2)) := by
  have V := actual_cut_derivative_at_infinity P U Y HC
  rw [BC] at V
  have H := V.add_const
    (κ b*qFamilyAlpha R a b*deriv (qFamilyAlpha R a) b+
      (qFamilyAlpha R a b)^2*deriv κ b/2)
  have Z : J/γ-κ b*qFamilyAlpha R a b*deriv (qFamilyAlpha R a) b+
      (κ b*qFamilyAlpha R a b*deriv (qFamilyAlpha R a) b+
      (qFamilyAlpha R a b)^2*deriv κ b/2) =
      J/γ+(qFamilyAlpha R a b)^2*deriv κ b/2 := by ring
  rw [Z] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (R b)] with r Hr
  obtain ⟨M',v'⟩ := qHairPath_fixedJet P Hr
  have Dα := (qFamilyAlpha_jet P.rd P.radius P.ad).differentiableAt
  rw [(qMixedFamilyCut_jet (μ:=μ) (γ:=γ) M' v' Dκ Dα).deriv,
      (qFamilyCutEnergy_jet (μ:=μ) (γ:=γ) M' v').deriv]
  ring

/-- The cutoff first-law observable on the actual hairy branch at fixed
mixed boundary coupling. At this stage J is the *measured* radius-independent
bulk charge. Identifying it with the moving-horizon area derivative does
not follow from the UV argument and is treated separately. -/
theorem fixed_hair_boundary_charge {μ γ : ℝ} (U : 0 < μ) (Y : γ ≠ 0) (g : ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0,
      let R := qTR g γ
      let y := qTY g γ
      let M := qWPM g γ R id (qTC g γ) y
      let v := qWPV R id y
      let χ := qWPL γ R id y b
      ∃ J, (∀ r, R b < r → qFirstFlux γ (M b) χ (v b) (qPDot M b)
        (qPDot v b) r = J) ∧
        Tendsto (fun r => deriv (qMixedFamilyCut μ γ M v
          (fun _ => qCritical μ) (qFamilyAlpha R id) r) b) atTop (𝓝 (J/γ)) := by
  filter_upwards [qThermal_path g γ] with b H
  obtain ⟨J,E⟩ := actual_first_current H.1 H.2
  refine ⟨J,E,?_⟩
  have D := moving_robin_cut_derivative H.1 U Y (differentiableAt_const _)
    (fixed_family_robin_coefficients U g γ b) E
  simpa using D

#print axioms actual_cut_derivative_at_infinity
#print axioms moving_robin_cut_derivative
#print axioms fixed_hair_boundary_charge
end
end AdS4CFT3.Scalar.Thermal
