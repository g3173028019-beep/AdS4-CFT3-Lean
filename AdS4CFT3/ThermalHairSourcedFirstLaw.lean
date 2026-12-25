import AdS4CFT3.ThermalHairGaugeFirstLaw
import AdS4CFT3.ThermalHairIsothermalEquilibria

/-!
# Finite first law with an explicit external mixed source

The counterterm continues to use the fixed physical coupling κ
when the solution has β≠κα. The remaining finite work is j dα,
where j=κα−β. This is obtained from the differentiated renormalized
Einstein charge, not by defining the energy as a line integral of a
putative thermodynamic one-form.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qHairBoundaryDrive (μ : ℝ) (R a κ : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) :=
  κ s*qFamilyAlpha R a s-qFamilyBeta R a y μ s

/-- Both physical controls are allowed to move. At j=0 this reduces
to the mixed-boundary first law established in C43. -/
theorem physical_driven_hair_first_law
    {μ g γ b : ℝ} {R a c κ : ℝ→ℝ} {y : ℝ→QSY}
    (P : QHairPath g γ R a c y b) (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ R a c y s)
    (M : 0<μ) (Y : γ≠0) (K : DifferentiableAt ℝ κ b) :
    HasDerivAt (qHairMixedEnergy μ γ R a κ y)
      (qHairLocalT g γ R a y b*deriv (qHairEntropy γ R) b+
       qHairBoundaryDrive μ R a κ y b*deriv (qFamilyAlpha R a) b+
       (qFamilyAlpha R a b)^2*deriv κ b/2) b := by
  obtain ⟨J,H⟩:=actual_first_current P ON
  have E:=physical_renormalized_mass_variation P ON.self_of_nhds M Y H
  have T:=actual_horizon_first_law P Y H
  have L:=(comoving_finite_part_first_jet P M Y).diff.hasDerivAt
  have A:=(qFamilyAlpha_jet P.rd P.radius P.ad).differentiableAt.hasDerivAt
  apply (L.fun_add ((K.hasDerivAt.fun_mul (A.fun_pow 2)).div_const 2)).congr_deriv
  rw [E,T,(qHairEntropy_jet P.rd).deriv]
  unfold qHairBoundaryDrive qHairLocalT; simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring

/-- A fixed-bath, fixed-κ Legendre observable. Locally minimizing this
quantity rather than E−TS corresponds to fixing the source j instead
of the vev α. The convention j=κα−β fixes the sign. -/
def qHairDrivenPotential (μ γ Tb κ : ℝ) (R a : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) :=
  qHairMixedEnergy μ γ R a (fun _=>κ) y s-Tb*qHairEntropy γ R s-
    qHairBoundaryDrive μ R a (fun _=>κ) y s*qFamilyAlpha R a s

/-- Along any differentiable actual family, the finite Legendre
variation has the entropy term whenever the bath and horizon
temperatures differ. At T_horizon=T_bath it reduces to −α dj. -/
theorem physical_driven_potential_variation {μ g γ b Tb κ : ℝ} {R a c : ℝ→ℝ} {y : ℝ→QSY}
    (P : QHairPath g γ R a c y b) (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ R a c y s)
    (M : 0<μ) (Y : γ≠0) (D : DifferentiableAt ℝ (qHairBoundaryDrive μ R a (fun _=>κ) y) b) :
    HasDerivAt (qHairDrivenPotential μ γ Tb κ R a y)
      ((qHairLocalT g γ R a y b-Tb)*deriv (qHairEntropy γ R) b-
       qFamilyAlpha R a b*deriv (qHairBoundaryDrive μ R a (fun _=>κ) y) b) b := by
  have F:=physical_driven_hair_first_law P ON M Y (differentiableAt_const κ)
  have S:=(qHairEntropy_jet (γ:=γ) P.rd).differentiableAt.hasDerivAt
  have A:=(qFamilyAlpha_jet P.rd P.radius P.ad).differentiableAt.hasDerivAt
  apply ((F.fun_sub (S.const_mul Tb)).fun_sub (D.hasDerivAt.fun_mul A)).congr_deriv
  rw [deriv_const]; ring

/-- C¹ regularity of the implicit contour makes the physical first
law available on a full germ, needed for a derivative of a derivative. -/
lemma QNonlinearIsotherm.regular_germ {g γ a : ℝ} {C : ℝ→ℝ}
    (H : QNonlinearIsotherm g γ a C) (P : QThChartPoint g γ (qFixBase g γ) (qFixedX g γ (a^2))) :
    let R:=qIsoR C; let y:=qIsoY g γ (qFixBase g γ) C
    ∀ᶠ t : ℝ in 𝓝 a, QHairPath g γ R id C y t ∧
      (∀ᶠ u : ℝ in 𝓝 t, QOnPath g γ R id C y u) ∧
      qHairLocalT g γ R id y t=qFixedTau g γ (a^2)/(4*Real.pi) := by
  let b:=qFixBase g γ
  have X : ContDiffAt ℝ 1 (qIsoX C) a := (contDiffAt_id.pow 2).prodMk H.smooth
  have x0 : qIsoX C a=qFixedX g γ (a^2) := by change (a^2,C a)=(a^2,qTC g γ a); rw [H.center]
  have W :=P.chart.state; have R:=P.radial; rw [←x0] at W R
  have RD : ContDiffAt ℝ 1 (qIsoR C) a := R.comp a X
  have YD : ContDiffAt ℝ 1 (qIsoY g γ b C) a := W.comp a X
  filter_upwards [RD.eventually (by decide),YD.eventually (by decide),H.smooth.eventually (by decide),
    eventually_eventually_nhds.mpr H.path.eqn,eventually_eventually_nhds.mpr H.exterior,H.physicalTemperature]
    with t Rj Yj Cj Q O T
  refine ⟨⟨Real.exp_pos _,Rj.differentiableAt one_ne_zero,differentiableAt_id,Cj.differentiableAt one_ne_zero,
    Yj.differentiableAt one_ne_zero,Q⟩,O,?_⟩
  have J:=actual_areal_temperature g γ (R:=qIsoR C t) (Real.exp_pos _)
    (qFromRatio_seed (qHairH_reg t (qIsoY g γ b C t).1))
  exact congrArg (·/(4*Real.pi)) (tendsto_nhds_unique J T)

#print axioms physical_driven_hair_first_law
#print axioms physical_driven_potential_variation
end
end AdS4CFT3.Scalar.Thermal
