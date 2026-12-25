import AdS4CFT3.ThermalQuotientCoupledMap

/-! Local exact coupled integral branch. The invertible derivative is
proved, not postulated: on the entire s=0 slice the nonlinear step is
constant in the Banach unknowns. The proof also yields local uniqueness
in the regular weighted amplitude chart. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qBaseY (g γ:ℝ):QSY:=qCombinedStep g γ (0,0)
def qBaseD (g γ:ℝ):QSD:=(0,qBaseY g γ)
lemma qImplicit_slice (g γ:ℝ)(y:QSY):qImplicitData g γ (0,y)=y-qBaseY g γ:=by rw[qImplicitData,qCombined_zero];rfl
lemma qImplicit_base (g γ:ℝ):qImplicitData g γ (qBaseD g γ)=0:=by rw[qBaseD,qImplicit_slice,sub_self]
def qDMap (g γ:ℝ):QSD→L[ℝ]QSY:=fderiv ℝ (qImplicitData g γ) (qBaseD g γ)
lemma qImplicit_strict (g γ:ℝ):HasStrictFDerivAt (qImplicitData g γ) (qDMap g γ) (qBaseD g γ):=
  (contDiffAt_snd.sub (qCombined_smooth g γ (qBaseY g γ))).hasStrictFDerivAt_fderiv one_ne_zero
lemma qImplicit_jacobian (g γ:ℝ):qDMap g γ ∘L ContinuousLinearMap.inr ℝ ℝ QSY=ContinuousLinearMap.id ℝ QSY:=by
  let i:=ContinuousLinearMap.inr ℝ ℝ QSY
  have D:HasFDerivAt (fun y:QSY=>qImplicitData g γ (0,y)) (qDMap g γ ∘L i) (qBaseY g γ):=(qImplicit_strict g γ).hasFDerivAt.comp (qBaseY g γ) i.hasFDerivAt
  have I:HasFDerivAt (fun y:QSY=>qImplicitData g γ (0,y)) (ContinuousLinearMap.id ℝ QSY) (qBaseY g γ):=by
    simp only[qImplicit_slice];exact (hasFDerivAt_id (𝕜:=ℝ) _).sub_const (qBaseY g γ)
  exact D.unique I
lemma qImplicit_invertible (g γ:ℝ):(qDMap g γ ∘L ContinuousLinearMap.inr ℝ ℝ QSY).IsInvertible:=by rw[qImplicit_jacobian];exact ⟨ContinuousLinearEquiv.refl ℝ QSY,rfl⟩
def qHairState (g γ:ℝ):ℝ→QSY:=(qImplicit_strict g γ).implicitFunctionOfProdDomain (qImplicit_invertible g γ)
theorem isothermal_integral_branch (g γ:ℝ):∀ᶠ s:ℝ in 𝓝 0,qHairState g γ s=qCombinedStep g γ (s,qHairState g γ s):=by
  have H:=(qImplicit_strict g γ).eventually_apply_implicitFunctionOfProdDomain (qImplicit_invertible g γ)
  rw[qImplicit_base] at H;exact H.mono fun s A=>sub_eq_zero.mp A
theorem isothermal_integral_limit (g γ:ℝ):Tendsto (qHairState g γ) (𝓝 0) (𝓝 (qBaseY g γ)):=
  (qImplicit_strict g γ).tendsto_implicitFunctionOfProdDomain (qImplicit_invertible g γ)
theorem isothermal_integral_local_unique (g γ:ℝ):∀ᶠ w:QSD in 𝓝 (qBaseD g γ),w.2=qCombinedStep g γ w ↔ qHairState g γ w.1=w.2:=by
  have H:=(qImplicit_strict g γ).eventually_apply_eq_iff_implicitFunctionOfProdDomain (qImplicit_invertible g γ)
  change ∀ᶠ w:QSD in 𝓝 (qBaseD g γ),qImplicitData g γ w=qImplicitData g γ (qBaseD g γ) ↔ qHairState g γ w.1=w.2 at H
  rw[qImplicit_base] at H;exact H.mono (fun w A=>by simpa only[qImplicitData,sub_eq_zero] using A)
#print axioms isothermal_integral_branch
#print axioms isothermal_integral_local_unique
end
end AdS4CFT3.Scalar.Thermal
