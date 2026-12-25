import AdS4CFT3.ThermalHairCharacteristicWave
import AdS4CFT3.ThermalHairSpacetimeCharge

/-!
# Bivariate characteristic coordinates for the constrained KG operator

Work with an honest jointly twice differentiable scalar h(v,r) in the
future-regular chart. Pull it back along (t,r) ↦ (t+τ(r),r).
All partials here are evaluated via the Fréchet derivative, including
the mixed radial-time jet. In particular the translation-induced term
in the Schwarzschild radial momentum is precisely r²∂ᵥh.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qCharLift (τ : ℝ→ℝ) (h : QBFArealChart→ℝ) (t r : ℝ) := h (t+τ r,r)
def qAdvVelocity (h : QBFArealChart→ℝ) (x : QBFArealChart) := qBFParamPartial h x.1 x.2
def qAdvSpatialFlux (D F : ℝ→ℝ) (h : QBFArealChart→ℝ) (x : QBFArealChart) :=
  qBFJacobiPrincipal D F x.2*qBFRadPartial h x.1 x.2

variable {R : ℝ} {D F : ℝ→ℝ} {h : QBFArealChart→ℝ}

lemma qChar_curve_jet {τ : ℝ→ℝ} {g : QBFArealChart→ℝ} (t : ℝ) {r k : ℝ}
    (A : HasDerivAt τ k r) (G : DifferentiableAt ℝ g (t+τ r,r)) :
    HasDerivAt (qCharLift τ g t)
      (qBFRadPartial g (t+τ r) r+k*qBFParamPartial g (t+τ r) r) r := by
  apply (G.hasFDerivAt.comp_hasDerivAt (f:=fun x=>(t+τ x,x)) r ((A.const_add t).prodMk (hasDerivAt_id' r))).congr_deriv
  change (fderiv ℝ g (t+τ r,r)) (k,1)=_
  have v : ((k,1):QBFArealChart)=(0,1)+k • ((1,0):QBFArealChart):=by ext <;> simp
  rw [v,map_add,map_smul]; rfl

lemma qChar_equal_time_jet {τ : ℝ→ℝ} {g : QBFArealChart→ℝ} (t r : ℝ) (G : DifferentiableAt ℝ g (t+τ r,r)) :
    HasDerivAt (fun a=>qCharLift τ g a r) (qBFParamPartial g (t+τ r) r) t :=
  G.hasFDerivAt.comp_hasDerivAt (f:=fun a=>(a+τ r,r)) t (((hasDerivAt_id' t).add_const (τ r)).prodMk (hasDerivAt_const t r))

private lemma qChar_eval_diff {g : QBFArealChart→ℝ} {x : QBFArealChart} (C : ContDiffAt ℝ 2 g x) (e : QBFArealChart) :
    DifferentiableAt ℝ (fun p=>fderiv ℝ g p e) x := by
  have K : ContDiffAt ℝ 1 (fderiv ℝ g) x:=C.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x (K.differentiableAt one_ne_zero).hasFDerivAt).differentiableAt

lemma qAdvVelocity_diff {x : QBFArealChart} (C : ContDiffAt ℝ 2 h x) : DifferentiableAt ℝ (qAdvVelocity h) x :=
  qChar_eval_diff C (1,0)

lemma qAdvSpatialFlux_diff {v r : ℝ} (C : ContDiffAt ℝ 2 h (v,r)) (P : DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) :
    DifferentiableAt ℝ (qAdvSpatialFlux D F h) (v,r) :=
  (P.comp (v,r) differentiableAt_snd).fun_mul (qChar_eval_diff C (0,1))

lemma qAdvFlux_cross {v r : ℝ} (C : ContDiffAt ℝ 2 h (v,r)) (P : DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) :
    qBFParamPartial (qAdvSpatialFlux D F h) v r=
      qBFJacobiPrincipal D F r*qBFRadPartial (qAdvVelocity h) v r := by
  have T:=qBFparam_slice_jet (qAdvSpatialFlux_diff C P)
  have U:=(qBFpartial_s_of_r_jet C).const_mul (qBFJacobiPrincipal D F r)
  have J:=(qBFrad_slice_jet (qAdvVelocity_diff C)).unique (qBFpartial_r_of_s_jet C)
  exact T.unique U |>.trans (congrArg (qBFJacobiPrincipal D F r*·) J.symm)

lemma qAdvFlux_slice {v r : ℝ} (C : ContDiffAt ℝ 2 h (v,r)) :
    qBFRadialMomentum D F (qBFFamilySlice h v) r=qAdvSpatialFlux D F h (v,r) := by
  unfold qBFRadialMomentum qAdvSpatialFlux qBFJacobiPrincipal
  rw [(qBFrad_slice_jet (C.differentiableAt (by norm_num))).deriv]

lemma qChar_radial_split {τ : ℝ→ℝ} {r t : ℝ}
    (P : qArealSpeed D F r≠0) (Z : HasDerivAt τ (qArealSpeed D F r)⁻¹ r) (C : DifferentiableAt ℝ h (t+τ r,r)) :
    qBFRadialMomentum D F (qCharLift τ h t) r=
      qCharLift τ (qAdvSpatialFlux D F h) t r+r^2*qCharLift τ (qAdvVelocity h) t r := by
  simp only [qBFRadialMomentum,(qChar_curve_jet t Z C).deriv,qCharLift,qAdvSpatialFlux,qAdvVelocity,qBFJacobiPrincipal]
  unfold qArealSpeed at P ⊢
  field_simp [left_ne_zero_of_mul P,right_ne_zero_of_mul P]

lemma qChar_time_acceleration {τ : ℝ→ℝ} {t r : ℝ} (C : ContDiffAt ℝ 2 h (t+τ r,r)) :
    HasDerivAt (fun a=>qCharLift τ h a r) (qCharLift τ (qAdvVelocity h) t r) t ∧
    HasDerivAt (fun a=>qCharLift τ (qAdvVelocity h) a r) (qCharLift τ (qAdvVelocity (qAdvVelocity h)) t r) t :=
  ⟨qChar_equal_time_jet _ _ (C.differentiableAt (by norm_num)),qChar_equal_time_jet _ _ (qAdvVelocity_diff C)⟩

#print axioms qAdvFlux_cross
#print axioms qChar_radial_split
end
end AdS4CFT3.Scalar.Thermal
