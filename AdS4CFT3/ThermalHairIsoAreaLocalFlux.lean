import AdS4CFT3.ThermalHairIsoAreaLocalSwap

/-!
# Local parameter representatives for the undressed scalar momentum

Only the compact mass, scalar, and first scalar derivative require a
genuine parameter-dependent Banach representative. The areal radius
and chart Jacobians are fixed radial multipliers. Once the momentum
and its nonlinear right hand side have representatives, the actual
mixed derivatives follow from the local fundamental theorem of
calculus on every exterior annulus.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoAreaP (g γ a : ℝ) : ℝ → ℝ :=
  qUndressedP (qAF (qIsoAreaMass g γ a)) (qIsoAreaField g γ a)

def qIsoAreaLoad (g γ a : ℝ) : ℝ → ℝ :=
  qUndressedLoad g γ (qIsoAreaMass g γ a) (qIsoAreaField g γ a)

lemma qIsoField_physical_slope {x : ℝ} (P : 1<x) (g γ a : ℝ) :
    HasDerivAt (qIsoAreaField g γ a)
      (qVUC id (qIsoAreaY g γ) a (qUAR 1 x)*qUDr 1 x) x := by
  have U := qUAR_mem zero_lt_one P
  exact qPull_jet (zero_lt_one.trans P).ne' (qPVC_jet id (qIsoAreaY g γ) a ⟨U.1,U.2.le⟩)

lemma qIsoSlope_at_compact {u : ℝ} (U : u∈Ioo (0:ℝ) 1) (g γ a : ℝ) :
    deriv (qIsoAreaField g γ a) (qIsoInvR u)=qVUC id (qIsoAreaY g γ) a u*qUDr 1 (qIsoInvR u) := by
  rw [(qIsoField_physical_slope (qIsoInvR_exterior U) g γ a).deriv,qIsoInvR_left U.1]

/-- The specialized archive's three primitive Banach representatives,
now evaluated on inverse-radius compact coordinates. -/
lemma qIsoArea_basic_reps {g γ b : ℝ} (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b)
    (W : QWindow) :
    QParamRep W b (fun s u => qIsoAreaField g γ s (qIsoInvR u)) ∧
    QParamRep W b (fun s u => deriv (qIsoAreaField g γ s) (qIsoInvR u)) ∧
    QParamRep W b (fun s u => qIsoAreaMass g γ s (qIsoInvR u)) := by
  obtain ⟨S,V⟩ := qRep_scalar P W
  have M := (qRep_mass P W).1
  refine ⟨S.congr ?_,(V.mul (qLocalUD_rep W b)).congr ?_,M.congr ?_⟩
  · apply Eventually.of_forall; intro s u U
    change qPVC id (qIsoAreaY g γ) s (qUAR 1 (qIsoInvR u))=_
    rw [qIsoInvR_left (W.inside U).1]
  · apply Eventually.of_forall; intro s u U
    exact qIsoSlope_at_compact (W.inside U) g γ s
  · apply Eventually.of_forall; intro s u U
    change qPMC g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) s (qUAR 1 (qIsoInvR u))=_
    rw [qIsoInvR_left (W.inside U).1]

/-- On every exterior compact window the mass-corrected blackening
factor and the undressed KG load depend differentiably on amplitude.
The differential equation itself is not used to declare regularity. -/
theorem qIsoArea_undressed_reps {g γ b : ℝ} (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b)
    (W : QWindow) :
    QParamRep W b (fun s u => qIsoAreaP g γ s (qIsoInvR u)) ∧
    QParamRep W b (fun s u => qIsoAreaLoad g γ s (qIsoInvR u)) := by
  obtain ⟨S,V,M⟩ := qIsoArea_basic_reps P W
  have R := qLocalInv_rep W b
  have K : QParamRep W b (fun s u => qAF (qIsoAreaMass g γ s) (qIsoInvR u)) := by
    apply (((R.pow 2).sub (QParamRep.const 1)).sub (((QParamRep.const 2).mul M).mul (qLocalInvRecip_rep W b))).congr
    apply Eventually.of_forall; intro s u _
    unfold qAF qBlack; ring
  have B : QParamRep W b (fun s u => qIsoAreaP g γ s (qIsoInvR u)) := ((R.pow 2).mul K).mul V
  have F : QParamRep W b (fun s u => qPotentialD g (qIsoAreaField g γ s (qIsoInvR u))) :=
    ((QParamRep.const (-(9/4:ℝ))).mul S).add ((QParamRep.const g).mul (S.pow 3))
  exact ⟨B,((R.pow 2).mul F).sub ((((QParamRep.const γ).mul R).mul (V.pow 2)).mul B)⟩

/-- Pointwise functional differentiation of φ′ is valid at fixed
physical r. In particular it is the radial derivative of the actual
fixed-area scalar tangent. -/
theorem qIsoArea_slope_swap {g γ b r : ℝ}
    (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b) (p : 1<r) :
    DifferentiableAt ℝ (fun s => deriv (qIsoAreaField g γ s) r) b ∧
    HasDerivAt (qIsoAreaTangentField g γ b)
      (deriv (fun s => deriv (qIsoAreaField g γ s) r) b) r := by
  let U := qUAR_mem zero_lt_one p
  let W := qWindowAt U
  obtain ⟨S,V,_⟩ := qIsoArea_basic_reps P W
  have a := qRep_diff V (qWindowAt_center U)
  rw [qIsoInvR_right p] at a
  exact ⟨a,qIsoArea_swap p S (V.mul (qLocalInvDeriv_rep W b))
    (Eventually.of_forall fun s => fun x h => (qIsoField_physical_slope h g γ s).differentiableAt.hasDerivAt)⟩

/-- The differentiated undressed KG equation for the **actual**
fixed-area regular family, with its local radial derivative and actual
Banach parameter derivative in their physical variables. -/
theorem qIsoArea_flux_swap {g γ b r : ℝ}
    (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b)
    (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) s)
    (p : 1<r) : HasDerivAt (qPDot (qIsoAreaP g γ) b) (qPDot (qIsoAreaLoad g γ) b r) r := by
  let W := qWindowAt (qUAR_mem zero_lt_one p)
  obtain ⟨B,J⟩ := qIsoArea_undressed_reps P W
  apply qIsoArea_swap p B (J.mul (qLocalInvDeriv_rep W b))
  filter_upwards [ON] with s S x X
  exact qAreal_undressed_jet S X

#print axioms qIsoArea_slope_swap
#print axioms qIsoArea_flux_swap
end
end AdS4CFT3.Scalar.Thermal
