import AdS4CFT3.ThermalQuotientFirstWindow
/-! Commuting one areal derivative with a parameter variation of a
local Banach-profile family. The horizon motion contributes all three
chain-rule terms, including the mixed derivative of R²/r². -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
lemma qRep_move {W:QWindow}{b:ℝ}{F:ℝ→ℝ→ℝ}{u:ℝ→ℝ}{du p:ℝ}(F0:QParamRep W b F)
    (U:HasDerivAt u du b)(X:u b∈W.mid)(D:HasDerivAt (F b) p (u b)):
    HasDerivAt (fun s=>F s (u s)) (deriv (fun s=>F s (u b)) b+p*du) b:=by
  obtain ⟨k,Q,K⟩:=F0
  have E:qEvaluate (k b)=ᶠ[𝓝 (u b)] F b:=by filter_upwards[isOpen_Ioo.mem_nhds X] with v V using (K.self_of_nhds v V).symm
  have J:=qEval_moving Q.hasDerivAt U (D.congr_of_eventuallyEq E)
  have A:=((qClEv (u b)).hasFDerivAt.comp_hasDerivAt b Q.hasDerivAt).congr_of_eventuallyEq (K.mono fun s H=>H (u b) X)
  rw[A.deriv];apply J.congr_of_eventuallyEq;filter_upwards[K,U.continuousAt.eventually (isOpen_Ioo.mem_nhds X)] with s H V using H (u s) V
def qWarp (R:ℝ→ℝ)(F:ℝ→ℝ→ℝ)(s r:ℝ):ℝ:=F s (qUAR (R s) r)
def qPDot (F:ℝ→ℝ→ℝ)(s r:ℝ):ℝ:=deriv (fun x=>F x r) s
lemma qUW_r {R r d:ℝ}(P:0<r):HasDerivAt (fun x=>2*qUAR R x*d/R) (2*qUDr R r*d/R) r:=(((qUAR_jet R P.ne').const_mul 2).mul_const d).div_const R
lemma qUW_s {R:ℝ→ℝ}{b d r:ℝ}(A:0<R b)(P:0<r)(D:HasDerivAt R d b):
    HasDerivAt (fun s=>qUDr (R s) r) (2*qUDr (R b) r*d/(R b)) b:=by
  apply (((qUAR_param D A P).const_mul (-2)).div_const r).congr_deriv;unfold qUDr;ring
theorem qWarp_swap {W:QWindow}{b r d:ℝ}{R:ℝ→ℝ}{F G:ℝ→ℝ→ℝ}(A:0<R b)(P:0<r)(D:HasDerivAt R d b)
    (X:qUAR (R b) r∈W.mid)(Fr:QParamRep W b F)(Gr:QParamRep W b G)
    (H:∀ᶠ s:ℝ in 𝓝 b,∀u∈W.mid,HasDerivAt (F s) (G s u) u)
    (GG:DifferentiableAt ℝ (G b) (qUAR (R b) r)):
    HasDerivAt (qPDot (qWarp R F) b)
      (deriv (fun s=>G s (qUAR (R s) r)*qUDr (R s) r) b) r:=by
  let u:=qUAR (R b) r;let up:=qUDr (R b) r;let us:=2*u*d/(R b);let urs:=2*up*d/(R b)
  have U:=qUAR_jet (R b) P.ne';have V:=qUAR_param D A P;have S:=qParam_swap Gr X (qRep_diff Fr X) H
  have E:qPDot (qWarp R F) b=ᶠ[𝓝 r] (fun x=>qPDot F b (qUAR (R b) x)+G b (qUAR (R b) x)*(2*qUAR (R b) x*d/(R b))):=by
    filter_upwards[U.continuousAt.eventually (isOpen_Ioo.mem_nhds X),Ioi_mem_nhds P] with x W Q
    exact (qRep_move Fr (qUAR_param D A Q) W (H.self_of_nhds _ W)).deriv
  have J:=(qRep_move Gr V X GG.hasDerivAt).fun_mul (qUW_s A P D)
  rw[J.deriv];apply (((S.comp r U).fun_add ((GG.hasDerivAt.comp r U).fun_mul (qUW_r (R:=R b) (d:=d) P))).congr_of_eventuallyEq E).congr_deriv
  dsimp only[Function.comp_apply];ring
#print axioms qWarp_swap
end
end AdS4CFT3.Scalar.Thermal
