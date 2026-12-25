import AdS4CFT3.ThermalHairGreenIdentity

/-!
# Elimination and reconstruction for static linearized Einstein–scalar perturbations

The homogeneous **coupled** equations are not the probe KG equation.
Writing D=e^(-χ), P=D r² F φ′, m=δM, z=δχ and w=δφ, the Einstein
constraint implies that J=D m−γ P w is constant. The lapse perturbation
then cancels from the linearized KG equation. The exact equation is

    (D r² F w′)′ = [D r² V″(φ) + (2γ r P φ′)′] w + 2J (r φ′)′.

In particular the differential operator for J=0 contains a genuine
gravitational term, not just the curvature of the scalar potential.
Conversely we recover the mass and the full linearized KG equation from
a solution of that scalar problem and the first-order lapse equation.
There is no division by φ′ or F, and the forward implication does not
divide even by D. All derivatives below are actual derivatives of
real-valued areal fields. The statements concern static homogeneous
perturbations, not unrestricted dynamical stability.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- v1 and v2 below stand for V′(φ(r)) and V″(φ(r)), respectively.
The background lapse equation is in D variables; χ′=−γrφ′². -/
structure QBFJacobiBackground (R γ : ℝ) (D F φ v1 : ℝ → ℝ) : Prop where
  lapse : ∀ r, R<r → HasDerivAt D (γ*r*(deriv φ r)^2*D r) r
  scalar₂ : ∀ r, R<r → DifferentiableAt ℝ (deriv φ) r
  kg : ∀ r, R<r → HasDerivAt (qBFRadialMomentum D F φ) (D r*r^2*v1 r) r

def qBFJacobiCurrent (γ : ℝ) (D F φ m w : ℝ → ℝ) (r : ℝ) : ℝ :=
  D r*m r-γ*qBFRadialMomentum D F φ r*w r

def qBFJacobiMomentum (D F φ m z w : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFRadialMomentum D F w r-z r*qBFRadialMomentum D F φ r -
    2*D r*r*m r*deriv φ r

def qBFJacobiMassLoad (γ : ℝ) (F φ v1 m w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(γ*r*(deriv φ r)^2)*m r+
    γ*r^2*(F r*deriv φ r*deriv w r+v1 r*w r)

def qBFJacobiLapseLoad (γ : ℝ) (φ w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -2*γ*r*deriv φ r*deriv w r

/-- Direct linearization of the Einstein mass and lapse constraints and
the divergence-form scalar equation at *fixed areal radius*. -/
structure QBFJacobiTangent (R γ : ℝ) (D F φ v1 v2 m z w : ℝ → ℝ) : Prop where
  scalar : ∀ r, R<r → DifferentiableAt ℝ w r
  mass : ∀ r, R<r → HasDerivAt m (qBFJacobiMassLoad γ F φ v1 m w r) r
  lapse : ∀ r, R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ w r) r
  kg : ∀ r, R<r → HasDerivAt (qBFJacobiMomentum D F φ m z w)
    (D r*r^2*(v2 r*w r-z r*v1 r)) r

def qBFBackreactionWeight (γ : ℝ) (D F φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2*γ*r*qBFRadialMomentum D F φ r*deriv φ r

def qBFHairSlope (φ : ℝ → ℝ) (r : ℝ) : ℝ := r*deriv φ r

def qBFJacobiPotential (γ : ℝ) (D F φ v2 : ℝ → ℝ) (r : ℝ) : ℝ :=
  D r*r^2*v2 r+deriv (qBFBackreactionWeight γ D F φ) r

def qBFJacobiLoad (γ J : ℝ) (D F φ v2 w : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFJacobiPotential γ D F φ v2 r*w r + 2*J*deriv (qBFHairSlope φ) r

lemma QBFJacobiBackground.slope_diff {R γ r : ℝ} {D F φ v1 : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (P : R<r) :
    DifferentiableAt ℝ (qBFHairSlope φ) r :=
  differentiableAt_id.fun_mul (A.scalar₂ r P)

lemma QBFJacobiBackground.weight_diff {R γ r : ℝ} {D F φ v1 : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (P : R<r) :
    DifferentiableAt ℝ (qBFBackreactionWeight γ D F φ) r := by
  exact (((hasDerivAt_id' r).const_mul (2*γ)).fun_mul
    (A.kg r P)).differentiableAt.fun_mul (A.scalar₂ r P)

/-- Radial conservation is obtained from the linearized mass constraint
rather than imposed as another perturbation equation. -/
lemma qBFJacobiCurrent_jet {R γ r : ℝ} {D F φ v1 v2 m z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (T : QBFJacobiTangent R γ D F φ v1 v2 m z w)
    (P : R<r) : HasDerivAt (qBFJacobiCurrent γ D F φ m w) 0 r := by
  apply (((A.lapse r P).fun_mul (T.mass r P)).fun_sub
    (((A.kg r P).const_mul γ).fun_mul (T.scalar r P).hasDerivAt)).congr_deriv
  unfold qBFJacobiMassLoad qBFRadialMomentum
  ring

lemma qBFJacobiCurrent_constant {R γ : ℝ} {D F φ v1 v2 m z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (T : QBFJacobiTangent R γ D F φ v1 v2 m z w) :
    ∃ J, ∀ r, R<r → qBFJacobiCurrent γ D F φ m w r=J := by
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ p => (qBFJacobiCurrent_jet A T p).differentiableAt.differentiableWithinAt)
    (fun _ p => (qBFJacobiCurrent_jet A T p).deriv)

private lemma qBFJacobiMomentum_elim {r γ J : ℝ} {D F φ m z w : ℝ → ℝ}
    (H : qBFJacobiCurrent γ D F φ m w r=J) :
    qBFRadialMomentum D F w r =
      qBFJacobiMomentum D F φ m z w r+z r*qBFRadialMomentum D F φ r+
        qBFBackreactionWeight γ D F φ r*w r+2*J*qBFHairSlope φ r := by
  unfold qBFJacobiCurrent at H
  unfold qBFJacobiMomentum qBFBackreactionWeight qBFHairSlope
  linear_combination (norm := ring_nf) (2*r*deriv φ r)*H

/-- Forward reduction. A nonzero first-law charge is a specific source
in the scalar Jacobi equation; it cannot be dropped by a lapse shift. -/
theorem bf_static_einstein_scalar_reduce {R γ J : ℝ} {D F φ v1 v2 m z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (T : QBFJacobiTangent R γ D F φ v1 v2 m z w)
    (H : ∀ r, R<r → qBFJacobiCurrent γ D F φ m w r=J) :
    QBFLoadedMode R D F (qBFJacobiLoad γ J D F φ v2 w) w := by
  refine ⟨T.scalar,?_⟩
  intro r P
  have E := (((T.kg r P).fun_add ((T.lapse r P).fun_mul (A.kg r P))).fun_add
    ((A.weight_diff P).hasDerivAt.fun_mul (T.scalar r P).hasDerivAt)).fun_add
    ((A.slope_diff P).hasDerivAt.const_mul (2*J))
  apply (E.congr_of_eventuallyEq (show qBFRadialMomentum D F w =ᶠ[𝓝 r] _ from by
    filter_upwards [Ioi_mem_nhds P] with t Q
    exact qBFJacobiMomentum_elim (H t Q))).congr_deriv
  unfold qBFJacobiLapseLoad qBFJacobiLoad qBFJacobiPotential
  change _ = (_+deriv (qBFBackreactionWeight γ D F φ) r)*w r+
    2*J*deriv (qBFHairSlope φ) r
  simp only [qBFBackreactionWeight]
  ring

/-- Reconstructed fixed-areal mass; there is one integration constant J
and no division by the background scalar gradient. -/
def qBFMassRebuild (γ J : ℝ) (D F φ w : ℝ → ℝ) (r : ℝ) : ℝ :=
  (J+γ*qBFRadialMomentum D F φ r*w r)/D r

lemma qBFMassRebuild_readout {r γ J : ℝ} {D F φ w : ℝ → ℝ} (P : D r≠0) :
    qBFJacobiCurrent γ D F φ (qBFMassRebuild γ J D F φ w) w r=J := by
  unfold qBFJacobiCurrent qBFMassRebuild
  field_simp [P]; ring

lemma qBFMassRebuild_unique {r γ J : ℝ} {D F φ w m : ℝ → ℝ} (P : D r≠0)
    (H : qBFJacobiCurrent γ D F φ m w r=J) :
    m r=qBFMassRebuild γ J D F φ w r := by
  unfold qBFJacobiCurrent at H
  unfold qBFMassRebuild
  field_simp [P]; linear_combination H

lemma qBFMassRebuild_equation {R γ J r : ℝ} {D F φ v1 w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (P : R<r) (N : D r≠0)
    (W : DifferentiableAt ℝ w r) :
    HasDerivAt (qBFMassRebuild γ J D F φ w)
      (qBFJacobiMassLoad γ F φ v1 (qBFMassRebuild γ J D F φ w) w r) r := by
  have E := ((((A.kg r P).const_mul γ).fun_mul W.hasDerivAt).const_add J).fun_div (A.lapse r P) N
  apply E.congr_deriv
  unfold qBFJacobiMassLoad qBFMassRebuild qBFRadialMomentum
  field_simp [N]; ring

/-- Converse reduction including both gravitational constraints. The lapse
integration constant is unconstrained here, as required before fixing
the normalization of boundary time. -/
theorem bf_static_einstein_scalar_reconstruct {R γ J : ℝ} {D F φ v1 v2 z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (N : ∀ r, R<r → D r≠0)
    (V : QBFLoadedMode R D F (qBFJacobiLoad γ J D F φ v2 w) w)
    (Z : ∀ r, R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ w r) r) :
    QBFJacobiTangent R γ D F φ v1 v2 (qBFMassRebuild γ J D F φ w) z w := by
  refine ⟨V.scalar,fun r P => qBFMassRebuild_equation A P (N r P) (V.scalar r P),Z,?_⟩
  intro r P
  have E := (((V.equation r P).fun_sub ((Z r P).fun_mul (A.kg r P))).fun_sub
    ((A.weight_diff P).hasDerivAt.fun_mul (V.scalar r P).hasDerivAt)).fun_sub
    ((A.slope_diff P).hasDerivAt.const_mul (2*J))
  apply (E.congr_of_eventuallyEq (show
    qBFJacobiMomentum D F φ (qBFMassRebuild γ J D F φ w) z w =ᶠ[𝓝 r] _ from by
    filter_upwards [Ioi_mem_nhds P] with t Q
    have H := qBFJacobiMomentum_elim (z:=z) (qBFMassRebuild_readout
      (γ:=γ) (J:=J) (F:=F) (φ:=φ) (w:=w) (N t Q))
    linear_combination -H)).congr_deriv
  unfold qBFJacobiLapseLoad qBFJacobiLoad qBFJacobiPotential
  simp only [qBFBackreactionWeight]
  ring

/-- Equivalence for a metric with nonvanishing lapse. The backward
direction reconstructs rather than postulates the mass equation. -/
theorem bf_charge_reduced_iff {R γ J : ℝ} {D F φ v1 v2 z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (N : ∀ r, R<r → D r≠0)
    (Z : ∀ r, R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ w r) r) :
    QBFJacobiTangent R γ D F φ v1 v2 (qBFMassRebuild γ J D F φ w) z w ↔
      QBFLoadedMode R D F (qBFJacobiLoad γ J D F φ v2 w) w := by
  constructor
  · intro T; exact bf_static_einstein_scalar_reduce A T
      (fun r p => qBFMassRebuild_readout (N r p))
  · intro V; exact bf_static_einstein_scalar_reconstruct A N V Z

/-- The response and the mass integration constant are independent:
a change of the additive lapse gauge cannot alter J or w. -/
theorem QBFJacobiTangent.change_lapse_origin {R γ : ℝ} {D F φ v1 v2 m z w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (T : QBFJacobiTangent R γ D F φ v1 v2 m z w)
    (c : ℝ) : QBFJacobiTangent R γ D F φ v1 v2 m (fun r => z r+c) w := by
  refine ⟨T.scalar,T.mass,fun r p => (T.lapse r p).add_const c,?_⟩
  intro r p
  have E := (T.kg r p).fun_sub ((A.kg r p).const_mul c)
  apply (E.congr_of_eventuallyEq (Eventually.of_forall (fun t =>
    show qBFJacobiMomentum D F φ m (fun x => z x+c) w t=
      qBFJacobiMomentum D F φ m z w t-c*qBFRadialMomentum D F φ t from by
      unfold qBFJacobiMomentum; ring))).congr_deriv
  ring

#print axioms bf_static_einstein_scalar_reduce
#print axioms bf_static_einstein_scalar_reconstruct
#print axioms bf_charge_reduced_iff
end
end AdS4CFT3.Scalar.Thermal
