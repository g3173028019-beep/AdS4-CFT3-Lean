import AdS4CFT3.ThermalHairGaugeFirstLaw

/-!
# An actual constant-area nonlinear Einstein--scalar family

The boundary-coupling-fixed branch moves the horizon. Its amplitude
tangent generally has nonzero reduced mass charge and cannot simply
be substituted for the homogeneous Jacobi reference mode. Instead we
restrict the existing two-control Banach solution to c=0 and R=1.
This *different* family varies the boundary response at fixed horizon
area. Its tangent has identically zero charge on the entire exterior.
These solutions are not asserted to have the same κ or temperature.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoAreaY (g γ a : ℝ) : QSY := qFreeState g γ 0 (a^2,0)

def qIsoAreaW (g γ a : ℝ) : QSD := (a^2,qIsoAreaY g γ a)

def qIsoAreaMass (g γ : ℝ) : ℝ → ℝ → ℝ := qWPM g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ)

def qIsoAreaField (g γ : ℝ) : ℝ → ℝ → ℝ := qWPV (fun _ => 1) id (qIsoAreaY g γ)

def qIsoAreaLapse (g γ : ℝ) : ℝ → ℝ → ℝ := qWPL γ (fun _ => 1) id (qIsoAreaY g γ)

lemma qIsoAreaY_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qIsoAreaY g γ) 0 := by
  have T : ContDiffAt ℝ 1 (fun a : ℝ => (a^2,(0:ℝ))) 0 := by fun_prop
  have D := qFreeState_C1 g γ 0
  have Q : ((0:ℝ)^2,(0:ℝ))=(0,0) := by simp
  rw [←Q] at D; exact D.comp (f:=fun a : ℝ => (a^2,(0:ℝ))) 0 T

lemma qIsoArea_fixed_point (g γ : ℝ) : ∀ᶠ a : ℝ in 𝓝 0,
    qIsoAreaY g γ a=qFreeStep g γ 0 (a^2,qIsoAreaY g γ a) := by
  have T : Tendsto (fun a : ℝ => (a^2,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    qSquare_at_zero.prodMk_nhds tendsto_const_nhds
  exact T.eventually (two_parameter_hair_integral g γ 0)

lemma qIsoArea_metric_control (g γ : ℝ) : ∀ᶠ a : ℝ in 𝓝 0,
    |a^2| * ‖qFreeK g γ 0 (qIsoAreaW g γ a)‖<1 := by
  have W : ContDiffAt ℝ 1 (qIsoAreaW g γ) 0 :=
    (show ContDiffAt ℝ 1 (fun a : ℝ => a^2) 0 by fun_prop).prodMk (qIsoAreaY_C1 g γ)
  have S := qSection_smooth g γ (qIsoAreaY g γ 0)
  have J : qIsoAreaW g γ 0 = (0,qIsoAreaY g γ 0) := by simp [qIsoAreaW]
  have C : ContDiffAt ℝ 1 (qCSection g γ) (0,qIsoAreaY g γ 0) :=
    qShapeC_smooth contDiffAt_fst S.1 S.2.1 rfl
  rw [←J] at C
  have K := S.2.2; rw [←J] at K
  have F : ContinuousAt (fun a => qFreeK g γ 0 (qIsoAreaW g γ a)) 0 :=
    (K.continuousAt.comp W.continuousAt).add
      ((continuousAt_const.sub (C.continuousAt.comp W.continuousAt)).smul continuousAt_const)
  exact (((continuousAt_id.pow 2).abs.mul F.norm).eventually_lt continuousAt_const (by simp))

/-- Existence throughout a neighborhood of zero, not a background
hypothesis inserted into the tangent equations. The radial coefficients
satisfy the full archive areal system and F>0 for every r>1. -/
theorem qIsoArea_on_shell (g γ : ℝ) : ∀ᶠ b : ℝ in 𝓝 0,
    QOnPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b := by
  filter_upwards [qIsoArea_fixed_point g γ,qIsoArea_metric_control g γ] with a E S
  let y := qIsoAreaY g γ a
  let v := qHairField a y.1
  have D : qShapeShift 1=a^2*(0:ℝ) := by norm_num [qShapeShift]
  change QArealExterior g γ 1 (qPhysM 1 (qAreaMass g γ (a^2*0) v)) (qPull 1 (qSolvedLapse γ v)) (qPull 1 v)
  rw [←D]
  apply qArealData_of_compact g γ zero_lt_one (qFromRatio_seed (qHairH_reg a y.1))
    (fun u U => (qFromRatio_jet (qHairH_reg a y.1) ⟨U.1,U.2.le⟩).differentiableAt)
    (fun u U => qHairField_diff2 a y.1 U)
  · intro u U
    apply qPositive_black_of_flux zero_lt_one U.1
    let e : QInterval := ⟨u,Ioo_subset_Icc_self U⟩
    have B := qFree_Kmetric g γ a 0 E U
    change qAreaP (a^2*0) u-2*u*qAreaMass g γ (a^2*0) v u=
      (1+a^2*qFreeK g γ 0 (qIsoAreaW g γ a) e)*qP u at B
    rw [D]
    change 0<qAreaP (a^2*0) u-2*u*qAreaMass g γ (a^2*0) v u
    rw [B]
    apply mul_pos _ (mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 _))
    have Z : |a^2*qFreeK g γ 0 (qIsoAreaW g γ a) e|<1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((qFreeK g γ 0 (qIsoAreaW g γ a)).norm_coe_le_norm e)
        (abs_nonneg _)).trans_lt S
    linarith [(abs_lt.mp Z).1]
  · intro u U; rw [D]; exact free_radius_KG g γ a 0 E U

theorem qIsoArea_path (g γ : ℝ) : ∀ᶠ b : ℝ in 𝓝 0,
    QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b ∧
    ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) s := by
  filter_upwards [(qIsoAreaY_C1 g γ).eventually (by decide),
    eventually_eventually_nhds.mpr (qIsoArea_fixed_point g γ),eventually_eventually_nhds.mpr (qIsoArea_on_shell g γ)]
    with b B E O
  refine ⟨⟨zero_lt_one,differentiableAt_const _,differentiableAt_id,differentiableAt_const _,
    B.differentiableAt one_ne_zero,?_⟩,O⟩
  filter_upwards [E] with s S
  exact ⟨S,by norm_num [qShapeShift]⟩

/-- Since the actual horizon area is fixed, its first-law charge
vanishes exactly, not just at leading order in a. -/
theorem actual_isoareal_neutral_charge {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ r, 1<r → qFirstFlux γ (qIsoAreaMass g γ b) (qIsoAreaLapse g γ b)
      (qIsoAreaField g γ b) (qPDot (qIsoAreaMass g γ) b) (qPDot (qIsoAreaField g γ) b) r=0 := by
  filter_upwards [qIsoArea_path g γ] with b P
  obtain ⟨J,H⟩ := actual_first_current P.1 P.2
  have T := actual_horizon_first_law P.1 Y H
  have J0 : J=0 := by
    have Q : J/γ=0 := by simpa using T
    exact (div_eq_zero_iff.mp Q).resolve_right Y
  exact J0 ▸ H

/-- The mass tangent reconstructed from the physical scalar tangent.
No division by a vanishing scalar gradient is used. -/
theorem actual_isoareal_mass_from_hair {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ r, 1<r → qPDot (qIsoAreaMass g γ) b r =
      γ*r^2*qAF (qIsoAreaMass g γ b) r*deriv (qIsoAreaField g γ b) r*qPDot (qIsoAreaField g γ) b r := by
  filter_upwards [actual_isoareal_neutral_charge Y g] with b Q
  intro r R
  have J := Q r R
  unfold qFirstFlux qKGSurface at J
  apply mul_left_cancel₀ (Real.exp_ne_zero (-(qIsoAreaLapse g γ b r)))
  linear_combination J

#print axioms qIsoArea_on_shell
#print axioms actual_isoareal_neutral_charge
#print axioms actual_isoareal_mass_from_hair
end
end AdS4CFT3.Scalar.Thermal
