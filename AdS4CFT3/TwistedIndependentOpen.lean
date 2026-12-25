import AdS4CFT3.TwistedIndependentState
import AdS4CFT3.TwistedContinuation
/-! # Local persistence in the physical asymmetric strip for two independent chemical splittings
We compute the real partial Fréchet derivative of the actual complex residual,
then use strict dissipativity only where both chiral branches are valid. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Filter Chamber Chamber.Homotopy
open scoped Topology
def mResidual {N:ℕ}(p:Region)(q:ℝ×Point N):Point N:=mField p q.1 q.2-goal q.1
theorem openSpace (N:ℕ)(p:Region):IsOpen {w:Point N|space p w}:=by
  have E:{w:Point N|space p w}=⋂i:Fin N,⋂j:Fin N,{w:Point N|window p (dif w i j)}:=by ext w;simp [space]
  rw [E];apply isOpen_iInter_of_finite;intro i;apply isOpen_iInter_of_finite;intro j
  exact isOpen_Ioo.preimage (by unfold dif;fun_prop)
attribute [local irreducible] logChi in
theorem smoothResidual {N:ℕ}(p:Region)(t:ℝ){w:Point N}(h:space p w):ContDiffAt ℝ 1 (@mResidual N p) (t,w):=by
  have element(i j:Fin N):ContDiffAt ℝ 1 (fun y:ℝ×Point N=>logChi p (dif y.2 i j)) (t,w):=by
    have d:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>dif y.2 i j) (t,w):=by unfold dif;fun_prop
    exact ContDiffAt.comp (g:=logChi p) (f:=fun y:ℝ×Point N=>dif y.2 i j) (t,w) ((smooth_log (h i j)).restrict_scalars ℝ) d
  apply contDiffAt_pi.mpr;intro u
  have r:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>forceRow p y.2 u) (t,w):=by
    cases u with
    | inl i=>exact ContDiffAt.sum (fun j _=>element i j)
    | inr j=>exact ContDiffAt.sum (fun i _=>element i j)
  unfold mResidual;change ContDiffAt ℝ 1 (fun y:ℝ×Point N=> y.2 u+(y.1:ℂ)*forceRow p y.2 u-goal y.1 u) (t,w)
  have tc:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>(y.1:ℂ)) (t,w):=Complex.ofRealCLM.contDiff.contDiffAt.comp (t,w) contDiffAt_fst
  have x:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>y.2 u) (t,w):=by fun_prop
  exact (x.add (tc.mul r)).sub (contDiffAt_const.add (tc.mul contDiffAt_const))
private theorem path_coord {N:ℕ}(w v:Point N)(u:Cartan N):HasDerivAt (fun s:ℂ=>linPath w v s u) (v u) 0:=by
  simpa [linPath] using ((hasDerivAt_id' (0:ℂ)).mul_const (v u)).const_add (w u)
private theorem path_dif {N:ℕ}(w v:Point N)(i j:Fin N):
    HasDerivAt (fun s:ℂ=>dif (linPath w v s) i j) (dif v i j) 0:=(path_coord w v (high j)).sub (path_coord w v (low i))
def splitStage {N:ℕ}(p:Region)(t:ℝ)(w:Point N):Matrix (Cartan N) (Cartan N) ℂ:=
  jMatrix 1 (fun i j=>(t:ℂ)*coeff p (dif w i j))
attribute [local irreducible] logChi coeff in
theorem direction {N:ℕ}(p:Region)(t:ℝ){w:Point N}(h:space p w)(v:Point N):
    HasDerivAt (fun s:ℂ=>mResidual p (t,linPath w v s)) ((splitStage p t w).mulVec v) 0:=by
  have S(i j:Fin N):HasDerivAt (fun s:ℂ=>logChi p (dif (linPath w v s) i j)) (coeff p (dif w i j)*dif v i j) 0:=by
    have H:=log_deriv (h i j)
    have e:dif (linPath w v 0) i j=dif w i j:=by simp [dif,linPath]
    have V:HasDerivAt (logChi p) (coeff p (dif w i j)) (dif (linPath w v 0) i j):=e.symm ▸ H
    exact V.comp (0:ℂ) (path_dif w v i j)
  apply hasDerivAt_pi.mpr;intro u
  unfold splitStage;rw [jac_action];cases u with
  | inl i=>
    have a:=HasDerivAt.fun_sum (u:=univ) (fun j _=>S i j)
    apply (((path_coord w v (low i)).add (a.const_mul (t:ℂ))).sub_const (goal t (low i))).congr_deriv
    simp only [tangent,dif,one_mul,Finset.mul_sum,mul_assoc,low,high]
  | inr j=>
    have a:=HasDerivAt.fun_sum (u:=univ) (fun i _=>S i j)
    apply (((path_coord w v (high j)).add (a.const_mul (t:ℂ))).sub_const (goal t (high j))).congr_deriv
    simp only [tangent,dif,one_mul,Finset.mul_sum,mul_assoc,low,high]
theorem stageDet {N:ℕ}{p:Region}{t:ℝ}(ht:0≤t){w:Point N}(h:space p w):(splitStage p t w).det≠0:=by
  rcases ht.eq_or_lt with e|p
  · subst t;have J:splitStage p 0 w=1:=by
      ext u v;cases u <;>cases v <;>simp [splitStage,jMatrix,Matrix.one_apply]
    rw [J,Matrix.det_one];exact one_ne_zero
  · apply det_ne_zero_dissipative (k:=1) one_ne_zero
    intro i j;have e:=dissipative (h i j)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];nlinarith
theorem partialDerivative {N:ℕ}(p:Region)(t:ℝ){w:Point N}(h:space p w)(v:Point N):
    fderiv ℝ (@mResidual N p) (t,w) (0,v)=(splitStage p t w).mulVec v:=by
  have D:HasDerivAt (fun s:ℝ=>(t,linPath w v (s:ℂ))) (0,v) 0:=by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _)
    apply hasDerivAt_pi.mpr;intro u;exact (path_coord w v u).comp_ofReal
  have e:(t,linPath w v (↑(0:ℝ):ℂ))=(t,w):=by congr 1;funext u;simp [linPath]
  have d:=((smoothResidual p t h).differentiableAt one_ne_zero).hasFDerivAt
  have V:=d.comp_hasDerivAt_of_eq (0:ℝ) D e.symm
  have c:HasDerivAt (fun s:ℂ=>mResidual p (t,linPath w v s)) ((splitStage p t w).mulVec v) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using direction p t h v
  have realc:HasDerivAt (fun s:ℝ=>mResidual p (t,linPath w v (s:ℂ))) ((splitStage p t w).mulVec v) 0:=by
    apply hasDerivAt_pi.mpr;intro u;exact (hasDerivAt_pi.mp c u).comp_ofReal
  exact V.unique realc
theorem openLevelSet {N:ℕ}{p:Region}(c:Point N)(t:TwistedContinuation.Interval)(w:Point N)(W:space p w)(E:mResidual p (t,w)=c):
    ∀ᶠ s:TwistedContinuation.Interval in 𝓝 t,∃v:Point N,space p v ∧ mResidual p (s,v)=c:=by
  let D:=fderiv ℝ (@mResidual N p) ((t:ℝ),w);let J:=D.comp (ContinuousLinearMap.inr ℝ ℝ (Point N))
  have hd:HasStrictFDerivAt (mResidual p) D ((t:ℝ),w):=(smoothResidual p _ W).hasStrictFDerivAt ((smoothResidual p _ W).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ji:Function.Injective (splitStage p t w).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((splitStage p t w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (stageDet t.2.1 W)))
  have eq(v:Point N):J v=(splitStage p t w).mulVec v:=partialDerivative p t W v
  have inj:Function.Injective J:=fun a b e=>ji ((eq a).symm.trans (e.trans (eq b)))
  let equiv:Point N≃L[ℝ]Point N:=((J:Point N→ₗ[ℝ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have H:J.IsInvertible:=⟨equiv,rfl⟩
  let F:=fun x:ℝ×Point N=>mResidual p x-c
  have root:TwistedContinuation.Root F {x:Point N|space p x} t w:=⟨W,sub_eq_zero.mpr E⟩
  have G:=TwistedContinuation.local_persistence F _ (openSpace N p) t w root D (hd.sub_const c) H
  filter_upwards [G] with s hs;obtain ⟨v,hv⟩:=hs;exact ⟨v,hv.1,sub_eq_zero.mp hv.2⟩
theorem openState {N:ℕ}{p:Region}(t:TwistedContinuation.Interval)(w:Point N)(S:mState p t w):
    ∀ᶠ s:TwistedContinuation.Interval in 𝓝 t,∃v:Point N,mState p s v:=by
  filter_upwards [openLevelSet 0 t w S.1 (sub_eq_zero.mpr S.2)] with s hs
  obtain ⟨v,hv,E⟩:=hs;exact ⟨v,hv,sub_eq_zero.mp E⟩
#print axioms openState
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
