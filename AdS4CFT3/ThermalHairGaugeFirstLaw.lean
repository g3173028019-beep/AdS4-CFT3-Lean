import AdS4CFT3.ThermalHairMovingHorizon
import AdS4CFT3.ThermalHairCutoffDrift
import AdS4CFT3.ThermalHairUVJetTransport
import AdS4CFT3.ThermalHairMotionCalculus
/-!
# First law for the *differentiated finite energy* of the hairy solutions

The two independently controlled variations are compared here. The conserved
radial variational charge gives the derivative of the physical-cutoff mass,
whereas the constraint gives the derivative of the finite co-moving energy.
Their difference is an explicit dilation of the cutoff. Its vanishing at
infinity proves that differentiation commutes with removal of the regulator
for these solutions, without assuming it from differentiability alone.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qCutRadius (R : ℝ → ℝ) (u s : ℝ) : ℝ := R s / sqrt u

lemma qCutRadius_inverse {R : ℝ → ℝ} {u s : ℝ} (U : 0<u) (A : R s ≠ 0) :
    qUAR (R s) (qCutRadius R u s) = u := by
  unfold qUAR qCutRadius
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ A, Real.sq_sqrt U.le]

lemma qCutRadius_ext {R : ℝ → ℝ} {u s : ℝ} (A : 0 < R s) (U : u ∈ Ioo (0:ℝ) 1) :
    R s < qCutRadius R u s := by
  have V : sqrt u < 1 := by
    have h := Real.sq_sqrt U.1.le
    by_contra! n
    nlinarith [sq_nonneg (sqrt u-1),U.2]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr U.1)).mpr (by nlinarith [mul_lt_mul_of_pos_left V A])

lemma qCutRadius_jet {R : ℝ → ℝ} {b u : ℝ} (D : DifferentiableAt ℝ R b) :
    HasDerivAt (qCutRadius R u) (deriv R b/sqrt u) b := D.hasDerivAt.div_const _

lemma qCutRadius_rate {R : ℝ → ℝ} {b u : ℝ} (A : 0 < R b) (D : DifferentiableAt ℝ R b) :
    deriv (qCutRadius R u) b = qCutRadius R u b * (deriv R b / R b) := by
  rw [(qCutRadius_jet D).deriv]; unfold qCutRadius
  by_cases U : sqrt u = 0
  · simp [U]
  · field_simp [U,A.ne']

lemma qCutRadius_to_top {R : ℝ → ℝ} {b : ℝ} (A : 0 < R b) :
    Tendsto (fun u => qCutRadius R u b) (𝓝[>]0) atTop := by
  have T : Tendsto sqrt (𝓝[>](0:ℝ)) (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ((Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))),
      (by filter_upwards [self_mem_nhdsWithin] with u (h : 0<u) using Real.sqrt_pos.mpr h)⟩
  simpa only [qCutRadius,div_eq_mul_inv,Function.comp_apply] using
    (tendsto_inv_nhdsGT_zero.comp T).const_mul_atTop A

/-- Transfer a parameter jet from a fixed compact radius to its moving
physical surface. No joint smoothness at the edge of the exterior is used. -/
private lemma qWarp_moveJet {R : ℝ → ℝ} {b u : ℝ} {F : ℝ → ℝ → ℝ}
    (A : 0 < R b) (D : DifferentiableAt ℝ R b) (U : u ∈ Ioo (0:ℝ) 1)
    (Rep : QParamRep (qWindowAt U) b F) (Rad : DifferentiableAt ℝ (F b) u) :
    QMoveJet (qWarp R F) (qCutRadius R u) b := by
  let r := qCutRadius R u b
  have B : R b < r := qCutRadius_ext A U
  have r0 := A.trans B
  have W : u ∈ (qWindowAt U).mid := qWindowAt_center U
  have V : qUAR (R b) r = u := qCutRadius_inverse U.1 A.ne'
  have W' : qUAR (R b) r ∈ (qWindowAt U).mid := by simpa only [V] using W
  have fU : HasDerivAt (F b) (deriv (F b) u) (qUAR (R b) r) := by simpa only [V] using Rad.hasDerivAt
  have PhysP := qRep_move Rep (qUAR_param D.hasDerivAt A r0) W' fU
  have PhysR := qPull_jet r0.ne' fU
  have CompP := (qRep_diff Rep W).hasDerivAt
  have Move : (fun s => qWarp R F s (qCutRadius R u s)) =ᶠ[𝓝 b] (fun s => F s u) := by
    filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds A)] with s P
    unfold qWarp; rw [qCutRadius_inverse U.1 P.ne']
  refine ⟨PhysP.differentiableAt,PhysR.differentiableAt,?_⟩
  apply (CompP.congr_of_eventuallyEq Move).congr_deriv
  change deriv (fun s => F s u) b =
    deriv (fun s => F s (qUAR (R s) r)) b +
      deriv (qPull (R b) (F b)) r * deriv (qCutRadius R u) b
  rw [PhysP.deriv,PhysR.deriv,(qCutRadius_jet D).deriv,V,qUDr,V]
  dsimp only [r, qCutRadius]
  field_simp [A.ne',(Real.sqrt_pos.mpr U.1).ne'] <;> ring

/-- Jet of the complete renormalized energy at a co-moving physical
cutoff. The local counterterm changes as the radius moves; this is what
turns its motion into the full radial dilation density. -/
lemma qCutEnergy_motion {g γ μ b u : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (Hμ : 0 < μ) (U : u ∈ Ioo (0:ℝ) 1)
    (L : qRadLog μ (qCutRadius R u b) ≠ 0) :
    QMoveJet (fun s r => qFamilyCutEnergy μ γ
      (qWPM g γ R a c y) (qWPV R a y) r s) (qCutRadius R u) b := by
  let r := qCutRadius R u b
  have A := P.radius
  have V : 0 < r := A.trans (qCutRadius_ext A U)
  have D := (qCutRadius_jet (u:=u) P.rd).differentiableAt
  have M := qWarp_moveJet A P.rd U (qRep_mass P (qWindowAt U)).1
    (qPMC_jet g γ R a c y b U).differentiableAt
  have F := qWarp_moveJet A P.rd U (qRep_scalar P (qWindowAt U)).1
    (qPVC_jet a y b ⟨U.1,U.2.le⟩).differentiableAt
  have C := QMoveJet.radial D (qRadLocalCoeff_D Hμ V L).differentiableAt
  have S := QMoveJet.radial D
    (Real.hasDerivAt_rpow_const (x:=r) (p:=(3/2:ℝ)) (Or.inl V.ne')).differentiableAt
  exact (M.div_const γ).add (C.mul ((S.mul F).pow 2))

/-- Exact equality of the two cutoff formulas *before any limits*. -/
lemma qPhysical_comoving_cut_agree
    {g γ μ u b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (A : 0 < R b) (V : 0 < μ) (U : 0 < u) :
    qFamilyCutEnergy μ γ (qWPM g γ R a c y) (qWPV R a y)
      (qCutRadius R u b) b = qComovingCut μ g γ R a c y u b := by
  let r := qCutRadius R u b
  have B : 0 < r := div_pos A (Real.sqrt_pos.mpr U)
  have X := qBF_X_coord A B (a b) (y b).1
  have L := qLog_coord A V B
  have I : qUAR (R b) r = u := qCutRadius_inverse U A.ne'
  rw [I] at L X
  change qPMC g γ R a c y b (qUAR (R b) r)/γ+
    (3/4-1/(2*qRadLog μ r))*(qRadBF (qPull (R b) (qHairField (a b) (y b).1)) r)^2=_
  rw [I,L,X]
  unfold qComovingCut qLogCounter qPVC qHairField qFromRatio qStatic qCompactX qSchemeScale
  rw [mul_pow (R b ^ (3/2:ℝ)) _, qSourceWeight_sq A]
  field_simp [(Real.rpow_pos_of_pos U (3/4:ℝ)).ne'] <;> ring

/-- The derivative of the explicit finite part equals the limit of the
derivatives taken at *fixed areal radius*. The proof uses the vanishing
of the real radial cutoff drift, avoiding either a blanket C² hypothesis
or an unjustified swap of parameter differentiation with r→∞. -/
theorem physical_renormalized_mass_variation
    {μ g γ b J : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (ON : QOnPath g γ R a c y b)
    (V : 0 < μ) (Y : γ ≠ 0)
    (HC : ∀ r, R b < r →
      qFirstFlux γ (qWPM g γ R a c y b) (qWPL γ R a y b)
        (qWPV R a y b) (qPDot (qWPM g γ R a c y) b)
        (qPDot (qWPV R a y) b) r = J) :
    deriv (qFamilyRenEnergy μ γ R a y) b =
      J/γ-qFamilyBeta R a y μ b*deriv (qFamilyAlpha R a) b := by
  let M := qWPM g γ R a c y
  let v := qWPV R a y
  let F := fun s r => qFamilyCutEnergy μ γ M v r s
  have T := qCutRadius_to_top P.radius
  have L : Tendsto (qRadLog μ) atTop atTop := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const V)
  have K : ∀ᶠ u : ℝ in 𝓝[>]0, QMoveJet F (qCutRadius R u) b := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(L.comp T).eventually (eventually_ne_atTop 0)] with u U N
    exact qCutEnergy_motion P V U N
  have J0 := (actual_cut_derivative_at_infinity P V Y HC).comp T
  have Dil := (actual_cutoff_dilation_vanishes P ON V Y).comp T
  have H := QMoveJet.cutoff_motion_limit K
      (Eventually.of_forall (fun u => qCutRadius_rate (u:=u) P.radius P.rd)) J0 Dil
  apply (comoving_finite_part_first_jet P V Y).identifies
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u (U : 0 < u)
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [P.rd.continuousAt.eventually (Ioi_mem_nhds P.radius)] with s S
  exact qPhysical_comoving_cut_agree S V U

def qHairEntropy (γ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := Real.pi*(R s)^2/γ

def qHairLocalT (g γ : ℝ) (R a : ℝ → ℝ) (y : ℝ → QSY) (s : ℝ) : ℝ :=
  qAreaTemperature g γ (R s) (qPVC a y s)/(4*Real.pi)

def qHairMixedEnergy (μ γ : ℝ) (R a κ : ℝ → ℝ) (y : ℝ → QSY) (s : ℝ) : ℝ :=
  qFamilyRenEnergy μ γ R a y s + κ s*(qFamilyAlpha R a s)^2/2

lemma qHairEntropy_jet {γ b : ℝ} {R : ℝ → ℝ} (D : DifferentiableAt ℝ R b) :
    HasDerivAt (qHairEntropy γ R) (2*Real.pi*R b*deriv R b/γ) b := by
  apply (((D.hasDerivAt.fun_pow 2).const_mul Real.pi).div_const γ).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- First law, with a varying double-trace coupling, for families that
actually solve the radial field equations and are differentiable in the
Banach parametrization. Both sides are derivatives of the *finite*
observables. The residual α² dκ/2 is not present at fixed coupling.
The use of the area entropy is the physical normalization assumption. -/
theorem physical_hair_mixed_first_law
    {μ g γ b : ℝ} {R a c κ : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b)
    (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ R a c y s)
    (V : 0 < μ) (Y : γ ≠ 0) (Dκ : DifferentiableAt ℝ κ b)
    (BC : qFamilyBeta R a y μ b = κ b*qFamilyAlpha R a b) :
    HasDerivAt (qHairMixedEnergy μ γ R a κ y)
      (qHairLocalT g γ R a y b*deriv (qHairEntropy γ R) b+
        (qFamilyAlpha R a b)^2*deriv κ b/2) b := by
  obtain ⟨J,HC⟩ := actual_first_current P ON
  have M := physical_renormalized_mass_variation P ON.self_of_nhds V Y HC
  have T := actual_horizon_first_law P Y HC
  have K := (comoving_finite_part_first_jet P V Y).diff.hasDerivAt
  have A := (qFamilyAlpha_jet P.rd P.radius P.ad).differentiableAt.hasDerivAt
  apply (K.fun_add ((Dκ.hasDerivAt.fun_mul (A.fun_pow 2)).div_const 2)).congr_deriv
  rw [M,T,BC,(qHairEntropy_jet P.rd).deriv]
  unfold qHairLocalT
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- No on-shell or mixed-boundary hypotheses remain to be supplied for
this instance: the finite fixed-coupling branch has dE=T dS for all
sufficiently small (including nonzero) amplitudes. -/
theorem physical_fixed_thermal_first_law {μ γ : ℝ} (V : 0 < μ) (Y : γ ≠ 0) (g : ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0,
      HasDerivAt (qHairMixedEnergy μ γ (qTR g γ) id (fun _ => qCritical μ) (qTY g γ))
        (qHairLocalT g γ (qTR g γ) id (qTY g γ) b*
          deriv (qHairEntropy γ (qTR g γ)) b) b := by
  filter_upwards [qThermal_path g γ] with b H
  simpa using physical_hair_mixed_first_law H.1 H.2 V Y (differentiableAt_const _)
    (fixed_family_robin_coefficients V g γ b)

#print axioms physical_renormalized_mass_variation
#print axioms physical_fixed_thermal_first_law
end
end AdS4CFT3.Scalar.Thermal
