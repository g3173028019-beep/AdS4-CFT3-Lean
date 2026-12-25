import AdS4CFT3.ThermalHairIsoAreaLocalFlux

/-!
# Transport of the local flux argument to any fixed areal horizon

The old unit-horizon inverse chart is used only after dilating physical
radius by the positive, parameter-independent R. Parameter derivatives
commute with this dilation without any assumption on the lapse.
This form applies to arbitrary archive QHairPath instances with
constant R and arbitrary differentiable shape control c.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qLevelRadius (R u : ℝ) := R*qIsoInvR u

lemma qLevelRadius_left {R u : ℝ} (R0 : 0<R) (U : 0<u) : qUAR R (qLevelRadius R u)=u := by
  apply Eq.trans _ (qIsoInvR_left U)
  change (R/(R*qIsoInvR u))^2=(1/qIsoInvR u)^2
  field_simp [R0.ne',(qIsoInvR_pos U).ne']

lemma qLevelRadius_right {R r : ℝ} (R0 : 0<R) (p : R<r) : qLevelRadius R (qUAR R r)=r := by
  unfold qLevelRadius qIsoInvR; rw [qUAR_sqrt R0 p]
  field_simp [R0.ne',(R0.trans p).ne']

lemma qLevelRadius_ext {R u : ℝ} (R0 : 0<R) (U : u∈Ioo (0:ℝ) 1) : R<qLevelRadius R u := by
  calc R=R*1 := (mul_one _).symm
       _<R*qIsoInvR u := mul_lt_mul_of_pos_left (qIsoInvR_exterior U) R0

lemma qLevel_rescaled_u {R r : ℝ} (R0 : 0<R) : qUAR 1 (r/R)=qUAR R r := by
  unfold qUAR; rw [one_div_div]

lemma qLevelRadius_rep (W : QWindow) (b R : ℝ) : QParamRep W b (fun _ u => qLevelRadius R u) :=
  (QParamRep.const R).mul (qLocalInv_rep W b)

lemma qLevelRadiusRecip_rep (W : QWindow) (b : ℝ) {R : ℝ} (R0 : 0<R) :
    QParamRep W b (fun _ u => 1/qLevelRadius R u) := by
  apply ((QParamRep.const R⁻¹).mul (qLocalInvRecip_rep W b)).congr
  apply Eventually.of_forall; intro s u h
  simp [qLevelRadius,one_div,mul_inv_rev,mul_comm]

lemma qLevelUD_rep (W : QWindow) (b : ℝ) {R : ℝ} (R0 : 0<R) :
    QParamRep W b (fun _ u => qUDr R (qLevelRadius R u)) := by
  apply QParamRep.radial
  intro u h
  have U := W.left.trans_le h.1
  have n : qLevelRadius R u≠0 := (mul_pos R0 (qIsoInvR_pos U)).ne'
  have I : ContinuousAt (qLevelRadius R) u := continuousAt_const.mul (qIsoInvR_c1 U).continuousAt
  have K := (qUAR_jet R n).continuousAt.comp I
  exact ((continuousAt_const.mul K).div I n).continuousWithinAt

/-- Scale covariance of the proved local exchange of parameter and
radial derivative. Both h and j are represented on every physical
exterior annulus. -/
theorem qLevel_radius_swap {R r b : ℝ} (R0 : 0<R) (p : R<r) {h j : ℝ → ℝ → ℝ}
    (B : ∀ W : QWindow, QParamRep W b (fun s u => h s (qLevelRadius R u)) ∧
      QParamRep W b (fun s u => j s (qLevelRadius R u)))
    (H : ∀ᶠ s : ℝ in 𝓝 b, ∀ x, R<x → HasDerivAt (h s) (j s x) x) :
    HasDerivAt (qPDot h b) (qPDot j b r) r := by
  let f := fun s x => h s (R*x)
  let k := fun s x => R*j s (R*x)
  have P : 1<r/R := (lt_div_iff₀ R0).mpr (by simpa)
  have n : R*(r/R)=r := by field_simp [R0.ne']
  let W := qWindowAt (qUAR_mem zero_lt_one P)
  obtain ⟨V,J⟩ := B W
  have K : HasDerivAt (qPDot f b) (qPDot k b (r/R)) (r/R) := by
    apply qIsoArea_swap P V (((QParamRep.const R).mul J).mul (qLocalInvDeriv_rep W b))
    filter_upwards [H] with s S x X
    have T : R<R*x := by simpa using mul_lt_mul_of_pos_left X R0
    apply ((S (R*x) T).comp x ((hasDerivAt_id' x).const_mul R)).congr_deriv
    unfold k; ring
  have T := K.comp r ((hasDerivAt_id' r).div_const R)
  have E : qPDot h b=ᶠ[𝓝 r] (qPDot f b ∘ fun x => x/R) := by
    apply Eventually.of_forall; intro x
    change deriv (fun s => h s x) b=deriv (fun s => h s (R*(x/R))) b
    rw [show R*(x/R)=x by field_simp [R0.ne']]
  apply (T.congr_of_eventuallyEq E).congr_deriv
  change deriv (fun s => R*j s (R*(r/R))) b*(1/R)=_
  rw [n,deriv_const_mul_field]; unfold qPDot; field_simp [R0.ne']

/-- Three primitive actual areal Banach representatives at fixed R,
without any restriction on the path's chart coordinate c. -/
lemma qLevel_basic_reps {g γ R b : ℝ} {c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ (fun _ => R) id c y b) (W : QWindow) :
    let φ := qWPV (fun _ => R) id y
    let M := qWPM g γ (fun _ => R) id c y
    QParamRep W b (fun s u => φ s (qLevelRadius R u)) ∧
    QParamRep W b (fun s u => deriv (φ s) (qLevelRadius R u)) ∧
    QParamRep W b (fun s u => M s (qLevelRadius R u)) := by
  obtain ⟨V,Z⟩ := qRep_scalar P W
  obtain ⟨M,_⟩ := qRep_mass P W
  refine ⟨V.congr ?_,(Z.mul (qLevelUD_rep W b P.radius)).congr ?_,M.congr ?_⟩
  · apply Eventually.of_forall; intro s u h
    change qPVC id y s (qUAR R (qLevelRadius R u))=_
    rw [qLevelRadius_left P.radius (W.inside h).1]
  · apply Eventually.of_forall; intro s u h
    let r := qLevelRadius R u
    have B := qLevelRadius_ext P.radius (W.inside h)
    have X : qUAR R r=u := qLevelRadius_left P.radius (W.inside h).1
    have J := qPull_jet (P.radius.trans B).ne' (qPVC_jet id y s ⟨(qUAR_mem P.radius B).1,(qUAR_mem P.radius B).2.le⟩)
    exact J.deriv.trans (by rw [X])
  · apply Eventually.of_forall; intro s u h
    change qPMC g γ (fun _ => R) id c y s (qUAR R (qLevelRadius R u))=_
    rw [qLevelRadius_left P.radius (W.inside h).1]

#print axioms qLevel_radius_swap
#print axioms qLevel_basic_reps
end
end AdS4CFT3.Scalar.Thermal
