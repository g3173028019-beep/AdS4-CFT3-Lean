import AdS4CFT3.ThermalQuotientFirstSource
/-! A local radial window carries parameter-differentiable continuous
profiles; the full solution may have singular coefficients at u=0,1.
This calculus proves commutation of the mixed derivatives actually
needed here without postulating a twice-differentiable bulk solution. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
structure QWindow where
  l:ℝ
  h:ℝ
  left:0<l
  nonempty:l<h
  right:h≤1
def QWindow.mid (W:QWindow):Set ℝ:=Ioo W.l W.h
lemma QWindow.inside (W:QWindow){x:ℝ}(X:x∈W.mid):x∈Ioo (0:ℝ) 1:=⟨W.left.trans X.1,X.2.trans_le W.right⟩
def QWindow.clip (W:QWindow)(x:ℝ):ℝ:=max W.l (min W.h x)
lemma QWindow.clip_mem (W:QWindow)(x:ℝ):W.clip x∈Icc W.l W.h:=⟨le_max_left _ _,max_le W.nonempty.le (min_le_left _ _)⟩
lemma QWindow.clip_eq (W:QWindow){x:ℝ}(X:x∈W.mid):W.clip x=x:=by rw[QWindow.clip,min_eq_right X.2.le,max_eq_right X.1.le]
def qWinP (W:QWindow)(f:ℝ→ℝ)(C:ContinuousOn f (Icc W.l W.h)):QProfile:=qPK (fun u=>f (W.clip u)) (C.comp (by unfold QWindow.clip;fun_prop) (fun u _=>W.clip_mem u))
lemma qWinP_eq (W:QWindow)(f:ℝ→ℝ)(C:ContinuousOn f (Icc W.l W.h)){u:ℝ}(U:u∈W.mid):qEvaluate (qWinP W f C) u=f u:=by
  rw[qEvalP_at _ (Ioo_subset_Icc_self (W.inside U))];change f (W.clip u)=_;rw[W.clip_eq U]
def QParamRep (W:QWindow)(b:ℝ)(F:ℝ→ℝ→ℝ):Prop:=∃k:ℝ→QProfile,DifferentiableAt ℝ k b ∧ ∀ᶠ s:ℝ in 𝓝 b,∀u∈W.mid,F s u=qEvaluate (k s) u
namespace QParamRep
variable {W:QWindow}{b:ℝ}{f g:ℝ→ℝ→ℝ}
lemma ofProfile {k:ℝ→QProfile}(K:DifferentiableAt ℝ k b):QParamRep W b (fun s u=>qEvaluate (k s) u):=⟨k,K,Eventually.of_forall fun _ _ _=>rfl⟩
lemma radial (f:ℝ→ℝ)(C:ContinuousOn f (Icc W.l W.h)):QParamRep W b (fun _ u=>f u):=⟨fun _=>qWinP W f C,differentiableAt_const _,Eventually.of_forall fun _ _ U=>(qWinP_eq _ _ _ U).symm⟩
lemma param {c:ℝ→ℝ}(C:DifferentiableAt ℝ c b):QParamRep W b (fun s _=>c s):=by
  let f:=fun s:ℝ=>c s • (1:QProfile)
  exact ⟨f,C.smul (differentiableAt_const _),Eventually.of_forall fun s u U=>by change c s=c s*1;ring⟩
lemma const (c:ℝ):QParamRep W b (fun _ _=>c):=param (differentiableAt_const _)
lemma add (F:QParamRep W b f)(G:QParamRep W b g):QParamRep W b (fun s u=>f s u+g s u):=by
  obtain ⟨k,D,K⟩:=F;obtain ⟨n,E,N⟩:=G;refine ⟨_,D.add E,?_⟩
  filter_upwards[K,N] with s X Y u U;rw[X u U,Y u U];rfl
lemma sub (F:QParamRep W b f)(G:QParamRep W b g):QParamRep W b (fun s u=>f s u-g s u):=by
  obtain ⟨k,D,K⟩:=F;obtain ⟨n,E,N⟩:=G;refine ⟨_,D.sub E,?_⟩
  filter_upwards[K,N] with s X Y u U;rw[X u U,Y u U];rfl
lemma mul (F:QParamRep W b f)(G:QParamRep W b g):QParamRep W b (fun s u=>f s u*g s u):=by
  obtain ⟨k,D,K⟩:=F;obtain ⟨n,E,N⟩:=G;refine ⟨_,D.mul E,?_⟩
  filter_upwards[K,N] with s X Y u U;rw[X u U,Y u U];rfl
lemma pow (F:QParamRep W b f)(j:ℕ):QParamRep W b (fun s u=>f s u^j):=by
  obtain ⟨k,D,K⟩:=F;refine ⟨_,D.pow j,?_⟩;filter_upwards[K] with s X u U;rw[X u U];rfl
lemma congr (F:QParamRep W b f)(E:∀ᶠ s:ℝ in 𝓝 b,∀u∈W.mid,g s u=f s u):QParamRep W b g:=by
  obtain ⟨k,D,K⟩:=F;exact ⟨k,D,by filter_upwards[K,E] with s X Y u U using (Y u U).trans (X u U)⟩
end QParamRep
def qClEv (u:ℝ):QProfile→L[ℝ]ℝ:=ContinuousMap.evalCLM ℝ ⟨qClamp u,qClamp_mem u⟩
lemma qRep_diff {W:QWindow}{b u:ℝ}{f:ℝ→ℝ→ℝ}(F:QParamRep W b f)(U:u∈W.mid):DifferentiableAt ℝ (fun s=>f s u) b:=by
  obtain ⟨k,D,K⟩:=F;apply ((qClEv u).differentiableAt.comp b D).congr_of_eventuallyEq;filter_upwards[K] with s X using X u U
def qPrimP:QProfile→L[ℝ]QProfile:=qKernelCLM false qUnit qUW_good
lemma qPrimP_jet (k:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qEvaluate (qPrimP k)) (qEvaluate k u) u:=by
  have C:=qEvaluate_cont k
  have D:HasDerivAt (fun v=>∫x in (0:ℝ)..v,qEvaluate k x) (qEvaluate k u) u:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  apply D.congr_of_eventuallyEq;filter_upwards[isOpen_Ioo.mem_nhds U] with x X
  rw[qEvalP_at _ (Ioo_subset_Icc_self X)];change (∫v in (0:ℝ)..x,qUnit v*qEvaluate k v)=_;simp[qUnit]
theorem qParam_swap {W:QWindow}{b u:ℝ}{f g:ℝ→ℝ→ℝ}(G:QParamRep W b g)(U:u∈W.mid)
    (P:DifferentiableAt ℝ (fun s=>f s u) b)(H:∀ᶠ s:ℝ in 𝓝 b,∀x∈W.mid,HasDerivAt (f s) (g s x) x):
    HasDerivAt (fun x=>deriv (fun s=>f s x) b) (deriv (fun s=>g s u) b) u:=by
  obtain ⟨k,D,K⟩:=G;let j:=fun s=>qPrimP (k s);let p:=qPrimP (deriv k b)
  have J:HasDerivAt j p b:=qPrimP.hasFDerivAt.comp_hasDerivAt b D.hasDerivAt
  have V:∀ᶠ s:ℝ in 𝓝 b,∀x∈W.mid,f s x=f s u+qEvaluate (j s) x-qEvaluate (j s) u:=by
    filter_upwards[H,K] with s F E
    have Q(x:ℝ)(X:x∈W.mid):HasDerivAt (fun t=>f s t-qEvaluate (j s) t) 0 x:=by
      apply ((F x X).fun_sub (qPrimP_jet (k s) (W.inside X))).congr_deriv;rw[E x X];ring
    intro x X;have Z:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun x X=>(Q x X).differentiableAt.differentiableWithinAt) (fun x X=>(Q x X).deriv) X U
    change f s x-qEvaluate (j s) x=f s u-qEvaluate (j s) u at Z;linarith
  have F:(fun x=>deriv (fun s=>f s x) b)=ᶠ[𝓝 u](fun x=>deriv (fun s=>f s u) b+qEvaluate p x-qEvaluate p u):=by
    filter_upwards[isOpen_Ioo.mem_nhds U] with x X
    have Z:=((P.hasDerivAt.fun_add ((qClEv x).hasFDerivAt.comp_hasDerivAt b J)).fun_sub ((qClEv u).hasFDerivAt.comp_hasDerivAt b J))
    exact (Z.congr_of_eventuallyEq (V.mono fun s A=>A x X)).deriv
  have G:=((qClEv u).hasFDerivAt.comp_hasDerivAt b D.hasDerivAt).congr_of_eventuallyEq (K.mono fun s S=>S u U)
  rw[G.deriv];exact (((qPrimP_jet (deriv k b) (W.inside U)).const_add _).sub_const _).congr_of_eventuallyEq F
#print axioms qParam_swap
end
end AdS4CFT3.Scalar.Thermal
