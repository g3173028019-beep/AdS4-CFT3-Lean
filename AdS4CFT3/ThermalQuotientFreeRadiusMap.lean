import AdS4CFT3.ThermalQuotientHairRobin
/-! Two genuine control parameters of the integral Einstein–scalar system:
s=a² and c=(1−R⁻²)/s independent of temperature. Only the explicitly
identified affine radius deformation of the certified isothermal map is
added; all BF and mass integrations are shared. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qDeltaZ (w:QSD):QProfile:=qXP*(qB0P*qHSection w-(1-qUP)*qBDP*qSP*qASection w)-w.1 • (qBP*w.2.1)
def qDeltaN (γ:ℝ)(w:QSD):QProfile:=γ • qTSOp (qASection w^2)
def qDeltaShape (γ:ℝ)(w:QSD):QSY:=(qDeltaZ w,qDeltaN γ w)
def qFreeStep (g γ c:ℝ)(w:QSD):QSY:=qCombinedStep g γ w+(c-qCSection g γ w) • qDeltaShape γ w
def qFreeBase (g γ c:ℝ):QSY:=qFreeStep g γ c (0,0)
lemma qDelta_zero (γ:ℝ)(y:QSY):qDeltaShape γ (0,y)=qDeltaShape γ (0,0):=by simp[qDeltaShape,qDeltaZ,qDeltaN,qHSection_zero,qASection_zero]
lemma qFree_slice (g γ c:ℝ)(y:QSY):qFreeStep g γ c (0,y)=qFreeBase g γ c:=by rw[qFreeStep,qCombined_zero,qCSection_zero,qDelta_zero,qFreeBase,qFreeStep,qCSection_zero]
abbrev QControl:=ℝ×ℝ
abbrev QFreeDomain:=QControl×QSY
def qFreeExtract (w:QFreeDomain):QSD:=(w.1.1,w.2)
def qFreeResidual (g γ:ℝ)(w:QFreeDomain):QSY:=w.2-qFreeStep g γ w.1.2 (qFreeExtract w)
def qFreePoint (g γ c:ℝ):QFreeDomain:=((0,c),qFreeBase g γ c)
lemma qFreeExtract_smooth:ContDiff ℝ 1 qFreeExtract:=by unfold qFreeExtract;fun_prop
lemma qFree_smooth (g γ c:ℝ):ContDiffAt ℝ 1 (qFreeResidual g γ) (qFreePoint g γ c):=by
  let v:=qFreePoint g γ c;let y:=qFreeBase g γ c
  have E:ContDiffAt ℝ 1 qFreeExtract v:=qFreeExtract_smooth.contDiffAt
  have P:ContDiffAt ℝ 1 (fun w:QSD=>qPSolve w.2.1) (0,y):=by unfold qPSolve;fun_prop
  have H:ContDiffAt ℝ 1 qHSection (0,y):=contDiffAt_const.add (contDiffAt_fst.smul (qIGOp.contDiff.contDiffAt.comp _ P))
  have A:ContDiffAt ℝ 1 qASection (0,y):=H.add (contDiffAt_fst.smul (contDiffAt_const.mul P))
  have J:=qSection_smooth g γ y
  have C:ContDiffAt ℝ 1 (qCSection g γ) (0,y):=qShapeC_smooth contDiffAt_fst J.1 J.2.1 rfl
  have Z:ContDiffAt ℝ 1 qDeltaZ (0,y):=by unfold qDeltaZ;fun_prop (disch:=first|assumption)
  have N:ContDiffAt ℝ 1 (qDeltaN γ) (0,y):=by unfold qDeltaN;fun_prop (disch:=first|assumption)
  have De:ContDiffAt ℝ 1 (qDeltaShape γ) (qFreeExtract v):=Z.prodMk N
  have D:=De.comp v E
  have Be:ContDiffAt ℝ 1 (qCombinedStep g γ) (qFreeExtract v):=qCombined_smooth g γ y
  have B:=Be.comp v E
  change ContDiffAt ℝ 1 (qCSection g γ) (qFreeExtract v) at C
  have L:=C.comp v E
  unfold qFreeResidual qFreeStep;exact contDiffAt_snd.sub (B.add (((contDiffAt_snd.comp v contDiffAt_fst).sub L).smul D))
def qFreeDerivative (g γ c:ℝ):QFreeDomain→L[ℝ]QSY:=fderiv ℝ (qFreeResidual g γ) (qFreePoint g γ c)
lemma qFree_strict (g γ c:ℝ):HasStrictFDerivAt (qFreeResidual g γ) (qFreeDerivative g γ c) (qFreePoint g γ c):=(qFree_smooth g γ c).hasStrictFDerivAt_fderiv one_ne_zero
lemma qFree_residual_const (g γ c:ℝ)(y:QSY):qFreeResidual g γ ((0,c),y)=y-qFreeBase g γ c:=by unfold qFreeResidual qFreeExtract;rw[qFree_slice]
lemma qFree_residual_base (g γ c:ℝ):qFreeResidual g γ (qFreePoint g γ c)=0:=by rw[qFreePoint,qFree_residual_const,sub_self]
lemma qFree_jacobian (g γ c:ℝ):qFreeDerivative g γ c ∘L ContinuousLinearMap.inr ℝ QControl QSY=ContinuousLinearMap.id ℝ QSY:=by
  let i:=ContinuousLinearMap.inr ℝ QControl QSY
  have A:HasFDerivAt ((fun y:QSY=>((0,c),y)):QSY→QFreeDomain) i (qFreeBase g γ c):=by
    have E:HasFDerivAt (fun y:QSY=>(0,c)) (0:QSY→L[ℝ]QControl) (qFreeBase g γ c):=hasFDerivAt_const _ _
    convert E.prodMk (hasFDerivAt_id (𝕜:=ℝ) (qFreeBase g γ c)) using 1 <;> first|rfl|ext x <;> simp[i]
  have D:HasFDerivAt (fun y:QSY=>qFreeResidual g γ ((0,c),y)) (qFreeDerivative g γ c ∘L i) (qFreeBase g γ c):=(qFree_strict g γ c).hasFDerivAt.comp (qFreeBase g γ c) A
  have I:HasFDerivAt (fun y:QSY=>qFreeResidual g γ ((0,c),y)) (ContinuousLinearMap.id ℝ QSY) (qFreeBase g γ c):=by simp only[qFree_residual_const];exact (hasFDerivAt_id (𝕜:=ℝ) _).sub_const _
  exact D.unique I
lemma qFree_inv (g γ c:ℝ):(qFreeDerivative g γ c ∘L ContinuousLinearMap.inr ℝ QControl QSY).IsInvertible:=by rw[qFree_jacobian];exact ⟨ContinuousLinearEquiv.refl ℝ QSY,rfl⟩
def qFreeState (g γ c:ℝ):QControl→QSY:=(qFree_strict g γ c).implicitFunctionOfProdDomain (qFree_inv g γ c)
theorem two_parameter_hair_integral (g γ c:ℝ):∀ᶠ x:QControl in 𝓝 (0,c),qFreeState g γ c x=qFreeStep g γ x.2 (x.1,qFreeState g γ c x):=by
  have H:=(qFree_strict g γ c).eventually_apply_implicitFunctionOfProdDomain (qFree_inv g γ c)
  rw[qFree_residual_base] at H;exact H.mono fun x A=>sub_eq_zero.mp A
lemma qFreeState_jet (g γ c:ℝ):∃d:QControl→L[ℝ]QSY,HasStrictFDerivAt (qFreeState g γ c) d (0,c):=⟨_,(qFree_strict g γ c).hasStrictFDerivAt_implicitFunctionOfProdDomain (qFree_inv g γ c)⟩
#print axioms two_parameter_hair_integral
end
end AdS4CFT3.Scalar.Thermal
