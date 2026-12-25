import AdS4CFT3.TwistedFlavorStage
import AdS4CFT3.TwistedContinuation
/-! # Local persistence in the physical intersection of two translated strips
We compute the real partial Fréchet derivative of the actual complex residual,
then use strict dissipativity only where both chiral branches are valid. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Filter Chamber Chamber.Homotopy
open scoped Topology
def mResidual {N:ℕ}(m:ℝ)(p:ℝ×Point N):Point N:=mField m p.1 p.2-goal p.1
theorem openSpace (N:ℕ)(m:ℝ):IsOpen {w:Point N|space m w}:=by
  have E:{w:Point N|space m w}=⋂i:Fin N,⋂j:Fin N,{w:Point N|win m (dif w i j)}:=by ext w;simp [space]
  rw [E];apply isOpen_iInter_of_finite;intro i;apply isOpen_iInter_of_finite;intro j
  apply IsOpen.inter (isOpen_Ioo.preimage ?_) (isOpen_Ioo.preimage ?_)
  all_goals unfold dif;fun_prop
attribute [local fun_prop] Complex.contDiffAt_log in
private theorem smooth_single {a:ℂ}(h:InStrip a):ContDiffAt ℝ 1 Chamber.L a:=by
  obtain ⟨l,u⟩:=cut_free (inside h)
  have e:ContDiffAt ℂ 1 Chamber.L a:=by
    unfold Chamber.L;fun_prop (disch:=first | exact l | exact u)
  exact e.restrict_scalars ℝ
attribute [local irreducible] Chamber.L in
private theorem smooth_pair {m:ℝ}{a:ℂ}(h:win m a):ContDiffAt ℝ 1 (pairLog m) a:=by
  have p:ContDiffAt ℝ 1 (fun z:ℂ=>Chamber.L (z+imShift m)) a:=ContDiffAt.comp (g:=Chamber.L) (f:=fun z:ℂ=>z+imShift m) a (smooth_single h.1) (by fun_prop)
  have q:ContDiffAt ℝ 1 (fun z:ℂ=>Chamber.L (z-imShift m)) a:=ContDiffAt.comp (g:=Chamber.L) (f:=fun z:ℂ=>z-imShift m) a (smooth_single h.2) (by fun_prop)
  exact (p.add q).div_const 2
attribute [local irreducible] pairLog in
theorem smoothResidual {N:ℕ}(m t:ℝ){w:Point N}(h:space m w):ContDiffAt ℝ 1 (@mResidual N m) (t,w):=by
  have p(i j:Fin N):ContDiffAt ℝ 1 (fun y:ℝ×Point N=>pairLog m (dif y.2 i j)) (t,w):=by
    have d:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>dif y.2 i j) (t,w):=by unfold dif;fun_prop
    exact ContDiffAt.comp (g:=pairLog m) (f:=fun y:ℝ×Point N=>dif y.2 i j) (t,w) (smooth_pair (h i j)) d
  apply contDiffAt_pi.mpr;intro u
  have r:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>forceRow m y.2 u) (t,w):=by
    cases u with
    | inl i=>exact ContDiffAt.sum (fun j _=>p i j)
    | inr j=>exact ContDiffAt.sum (fun i _=>p i j)
  unfold mResidual;change ContDiffAt ℝ 1 (fun y:ℝ×Point N=> y.2 u+(y.1:ℂ)*forceRow m y.2 u-goal y.1 u) (t,w)
  have tc:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>(y.1:ℂ)) (t,w):=Complex.ofRealCLM.contDiff.contDiffAt.comp (t,w) contDiffAt_fst
  have x:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>y.2 u) (t,w):=by fun_prop
  exact (x.add (tc.mul r)).sub (contDiffAt_const.add (tc.mul contDiffAt_const))
private theorem path_coord {N:ℕ}(w v:Point N)(u:Cartan N):HasDerivAt (fun s:ℂ=>linPath w v s u) (v u) 0:=by
  simpa [linPath] using ((hasDerivAt_id' (0:ℂ)).mul_const (v u)).const_add (w u)
private theorem path_dif {N:ℕ}(w v:Point N)(i j:Fin N):
    HasDerivAt (fun s:ℂ=>dif (linPath w v s) i j) (dif v i j) 0:=(path_coord w v (high j)).sub (path_coord w v (low i))
def splitStage {N:ℕ}(m t:ℝ)(w:Point N):Matrix (Cartan N) (Cartan N) ℂ:=
  jMatrix 1 (fun i j=>(t:ℂ)*slope m (dif w i j))
attribute [local irreducible] pairLog slope in
theorem direction {N:ℕ}(m t:ℝ){w:Point N}(h:space m w)(v:Point N):
    HasDerivAt (fun s:ℂ=>mResidual m (t,linPath w v s)) ((splitStage m t w).mulVec v) 0:=by
  have S(i j:Fin N):HasDerivAt (fun s:ℂ=>pairLog m (dif (linPath w v s) i j)) (slope m (dif w i j)*dif v i j) 0:=by
    have H:=pair_deriv (h i j)
    have e:dif (linPath w v 0) i j=dif w i j:=by simp [dif,linPath]
    have V:HasDerivAt (pairLog m) (slope m (dif w i j)) (dif (linPath w v 0) i j):=e.symm ▸ H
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
theorem stageDet {N:ℕ}{m t:ℝ}(ht:0≤t){w:Point N}(h:space m w):(splitStage m t w).det≠0:=by
  rcases ht.eq_or_lt with e|p
  · subst t;have J:splitStage m 0 w=1:=by
      ext u v;cases u <;>cases v <;>simp [splitStage,jMatrix,Matrix.one_apply]
    rw [J,Matrix.det_one];exact one_ne_zero
  · apply det_ne_zero_dissipative (k:=1) one_ne_zero
    intro i j;have e:=slope_im (h i j)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];nlinarith
theorem partialDerivative {N:ℕ}(m t:ℝ){w:Point N}(h:space m w)(v:Point N):
    fderiv ℝ (@mResidual N m) (t,w) (0,v)=(splitStage m t w).mulVec v:=by
  have D:HasDerivAt (fun s:ℝ=>(t,linPath w v (s:ℂ))) (0,v) 0:=by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _)
    apply hasDerivAt_pi.mpr;intro u;exact (path_coord w v u).comp_ofReal
  have e:(t,linPath w v (↑(0:ℝ):ℂ))=(t,w):=by congr 1;funext u;simp [linPath]
  have d:=((smoothResidual m t h).differentiableAt one_ne_zero).hasFDerivAt
  have V:=d.comp_hasDerivAt_of_eq (0:ℝ) D e.symm
  have c:HasDerivAt (fun s:ℂ=>mResidual m (t,linPath w v s)) ((splitStage m t w).mulVec v) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using direction m t h v
  have realc:HasDerivAt (fun s:ℝ=>mResidual m (t,linPath w v (s:ℂ))) ((splitStage m t w).mulVec v) 0:=by
    apply hasDerivAt_pi.mpr;intro u;exact (hasDerivAt_pi.mp c u).comp_ofReal
  exact V.unique realc
theorem openState {N:ℕ}{m:ℝ}(t:TwistedContinuation.Interval)(w:Point N)(S:mState m t w):
    ∀ᶠ s:TwistedContinuation.Interval in 𝓝 t,∃v:Point N,mState m s v:=by
  let D:=fderiv ℝ (@mResidual N m) ((t:ℝ),w);let J:=D.comp (ContinuousLinearMap.inr ℝ ℝ (Point N))
  have hd:HasStrictFDerivAt (mResidual m) D ((t:ℝ),w):=(smoothResidual m _ S.1).hasStrictFDerivAt ((smoothResidual m _ S.1).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ji:Function.Injective (splitStage m t w).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((splitStage m t w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (stageDet t.2.1 S.1)))
  have eq(v:Point N):J v=(splitStage m t w).mulVec v:=partialDerivative m t S.1 v
  have inj:Function.Injective J:=fun a b e=>ji ((eq a).symm.trans (e.trans (eq b)))
  let equiv:Point N≃L[ℝ]Point N:=((J:Point N→ₗ[ℝ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have H:J.IsInvertible:=⟨equiv,rfl⟩
  have root:TwistedContinuation.Root (mResidual m) {x:Point N|space m x} t w:=⟨S.1,sub_eq_zero.mpr S.2⟩
  have G:=TwistedContinuation.local_persistence (mResidual m) _ (openSpace N m) t w root D hd H
  filter_upwards [G] with s hs;obtain ⟨v,hv⟩:=hs;exact ⟨v,hv.1,sub_eq_zero.mp hv.2⟩
#print axioms openState
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

