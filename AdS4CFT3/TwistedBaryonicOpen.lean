import AdS4CFT3.TwistedBaryonicState
/-! # The baryonic target has a local solution family without changing topological fugacity
The field itself is fixed and the target moves in opposite imaginary
directions at the two nodes. Its actual Cartan derivative is therefore
the same nonsingular independent-flavor matrix, not a postulated mass
response matrix. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Filter Chamber Chamber.Homotopy Independent
open scoped Topology
def residue {N:ℕ}(p:Region)(t η:ℝ)(x:ℝ×Point N):Point N:=mResidual p (t,x.2)-twist (x.1*η)
theorem smooth {N:ℕ}(p:Region)(t η s:ℝ){w:Point N}(h:space p w):ContDiffAt ℝ 1 (@residue N p t η) (s,w):=by
  have A:ContDiffAt ℝ 1 (fun v:ℝ×Point N=>mResidual p (t,v.2)) (s,w):=ContDiffAt.comp (g:=mResidual p) (f:=fun v:ℝ×Point N=>(t,v.2)) _ (smoothResidual p t h) (by fun_prop)
  have Y:ContDiffAt ℝ 1 (fun v:ℝ×Point N=>((v.1*η/2:ℝ):ℂ)) (s,w):=Complex.ofRealCLM.contDiff.contDiffAt.comp (s,w) (by fun_prop : ContDiffAt ℝ 1 (fun v:ℝ×Point N=>v.1*η/2) (s,w))
  have B:ContDiffAt ℝ 1 (fun v:ℝ×Point N=>twist (N:=N) (v.1*η)) (s,w):=by
    apply contDiffAt_pi.mpr;intro u;cases u with
    | inl i=>change ContDiffAt ℝ 1 (fun v:ℝ×Point N=>((v.1*η/2:ℝ):ℂ)*I) (s,w);exact Y.mul contDiffAt_const
    | inr i=>change ContDiffAt ℝ 1 (fun v:ℝ×Point N=> -(((v.1*η/2:ℝ):ℂ)*I)) (s,w);exact (Y.mul contDiffAt_const).neg
  exact A.sub B
private theorem realPath {N:ℕ}(w v:Point N)(u:Cartan N):HasDerivAt (fun r:ℝ=>linPath w v (r:ℂ) u) (v u) 0:=by
  have D:HasDerivAt (fun r:ℂ=>linPath w v r u) (v u) 0:=by simpa [linPath] using ((hasDerivAt_id' (0:ℂ)).mul_const (v u)).const_add (w u)
  exact D.comp_ofReal
theorem partialB {N:ℕ}(p:Region)(t η s:ℝ){w:Point N}(h:space p w)(v:Point N):
    fderiv ℝ (@residue N p t η) (s,w) (0,v)=(splitStage p t w).mulVec v:=by
  have D:HasDerivAt (fun r:ℝ=>(s,linPath w v (r:ℂ))) (0,v) 0:=by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _);apply hasDerivAt_pi.mpr;exact realPath w v
  have e:(s,linPath w v (↑(0:ℝ):ℂ))=(s,w):=by congr 1;funext u;simp [linPath]
  have dd:=((smooth p t η s h).differentiableAt one_ne_zero).hasFDerivAt
  have A:=dd.comp_hasDerivAt_of_eq (0:ℝ) D e.symm
  have u:HasDerivAt (fun r:ℂ=>mResidual p (t,linPath w v r)) ((splitStage p t w).mulVec v) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using direction p t h v
  have B:HasDerivAt (fun r:ℝ=>mResidual p (t,linPath w v (r:ℂ))) ((splitStage p t w).mulVec v) 0:=by
    apply hasDerivAt_pi.mpr;intro i;exact (hasDerivAt_pi.mp u i).comp_ofReal
  exact A.unique (B.sub_const (twist (s*η)))
theorem openState {N:ℕ}(p:Region){t:ℝ}(tp:0≤t)(η:ℝ)(s:TwistedContinuation.Interval)(w:Point N)(S:State p t (s*η) w):
    ∀ᶠ r:TwistedContinuation.Interval in 𝓝 s,∃v:Point N,State p t (r*η) v:=by
  let D:=fderiv ℝ (@residue N p t η) ((s:ℝ),w);let J:=D.comp (ContinuousLinearMap.inr ℝ ℝ (Point N))
  have H:=smooth p t η (s:ℝ) S.1
  have d:HasStrictFDerivAt (residue p t η) D ((s:ℝ),w):=H.hasStrictFDerivAt (H.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ji:Function.Injective (splitStage p t w).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((splitStage p t w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (stageDet tp S.1)))
  have eq(v:Point N):J v=(splitStage p t w).mulVec v :=partialB p t η s S.1 v
  have inj:Function.Injective J:=fun a b E=>ji ((eq a).symm.trans (E.trans (eq b)))
  let equiv:Point N≃L[ℝ]Point N:=((J:Point N→ₗ[ℝ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have inv:J.IsInvertible:=⟨equiv,rfl⟩
  have root:TwistedContinuation.Root (residue p t η) {x:Point N|space p x} s w:=⟨S.1,sub_eq_zero.mpr S.2⟩
  have G:=TwistedContinuation.local_persistence (residue p t η) _ (openSpace N p) s w root D d inv
  filter_upwards [G] with r hr;obtain ⟨v,hv⟩:=hr;exact ⟨v,hv.1,sub_eq_zero.mp hv.2⟩
#print axioms openState
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
