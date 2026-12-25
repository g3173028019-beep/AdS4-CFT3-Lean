import AdS4CFT3.ThermalQuotientFirstData
import AdS4CFT3.ThermalQuotientFirstSmooth
/-! A scalar variation evaluated at a fixed physical areal radius, not at
a fixed compactified coordinate when the horizon moves. Norm convergence
of profile slopes suffices for the moving evaluation; no false assumption
of operator-norm differentiability of point evaluation is made. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
lemma qEval_joint:Continuous (fun x:QProfile×ℝ=>qEvaluate x.1 x.2):=by
  have H:Continuous (fun u:ℝ=>(⟨qClamp u,qClamp_mem u⟩:QInterval)):=(by unfold qClamp;fun_prop : Continuous qClamp).subtype_mk qClamp_mem
  exact continuous_eval.comp (continuous_fst.prodMk (H.comp continuous_snd))
lemma qEval_moving {k:ℝ→QProfile}{u:ℝ→ℝ}{b du p:ℝ}{dk:QProfile}
    (K:HasDerivAt k dk b)(U:HasDerivAt u du b)(D:HasDerivAt (qEvaluate (k b)) p (u b)):
    HasDerivAt (fun x=>qEvaluate (k x) (u x)) (qEvaluate dk (u b)+p*du) b:=by
  have H:=qEval_joint.continuousAt.tendsto.comp (K.tendsto_slope.prodMk_nhds (U.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={b}ᶜ))))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (H.add (D.comp b U).tendsto_slope).congr'
  filter_upwards with x
  change qEvaluate (_root_.slope k b x) (u x)+_root_.slope (qEvaluate (k b) ∘ u) b x=_
  rw[slope_def_module,slope_def_field,slope_def_field]
  change (x-b)⁻¹*(qEvaluate (k x) (u x)-qEvaluate (k b) (u x))+(qEvaluate (k b) (u x)-qEvaluate (k b) (u b))/(x-b)=(qEvaluate (k x) (u x)-qEvaluate (k b) (u b))/(x-b)
  ring
def qRatioP (a:ℝ)(y:QSY):QProfile:=a • qHSection (a^2,y)
lemma qRatioP_eval (a:ℝ)(y:QSY){u:ℝ}(U:u∈Icc (0:ℝ) 1):qEvaluate (qRatioP a y) u=qHairH a y.1 u:=by
  rw[qEvalP_at _ U];let e:QInterval:=⟨u,U⟩
  change a*qHSection (a^2,y) e=a*qHExt (a^2) y.1 e;rw[qHExt_evaluate (a^2) y e]
lemma qRatioP_uv (a:ℝ)(y:QSY):qEvUV (qRatioP a y)=a:=by
  rw[show qEvUV (qRatioP a y)=qEvaluate (qRatioP a y) 0 from (qEvaluate_apply (qRatioP a y) qUZero).symm,qRatioP_eval a y (show (0:ℝ)∈Icc 0 1 from qUZero.2),qHairH_zero]
lemma qRatioP_diff {a:ℝ→ℝ}{y:ℝ→QSY}{b:ℝ}(A:DifferentiableAt ℝ a b)(Y:DifferentiableAt ℝ y b):DifferentiableAt ℝ (fun x=>qRatioP (a x) (y x)) b:=by
  unfold qRatioP qHSection qPSolve;fun_prop
lemma qCXR_deriv {a:ℝ→ℝ}{y:ℝ→QSY}{u:ℝ→ℝ}{b du:ℝ}{dk:QProfile}
    (K:HasDerivAt (fun x=>qRatioP (a x) (y x)) dk b)(U:HasDerivAt u du b)(W:u b∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>qCompactX (a x) (y x).1 (u x))
      (qRed (u b)*qEvaluate dk (u b)+deriv (qCompactX (a b) (y b).1) (u b)*du) b:=by
  let t:=u b;let k:=fun x=>qRatioP (a x) (y x);let h:=qHairH (a b) (y b).1
  have H:=qHairH_reg (a b) (y b).1;have D:=(H.jet t ⟨W.1,W.2.le⟩)
  have Eq:qEvaluate (k b)=ᶠ[𝓝 t] h:=by filter_upwards[isOpen_Ioo.mem_nhds W] with v V using qRatioP_eval _ _ (Ioo_subset_Icc_self V)
  have J:=qEval_moving K U (D.congr_of_eventuallyEq Eq)
  have Z:HasDerivAt (qRed ∘ u) (deriv qRed t*du) b:=(qRed_diff W.1).hasDerivAt.comp b U
  apply ((Z.fun_mul J).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards[U.continuousAt.eventually (isOpen_Ioo.mem_nhds W)] with x X;unfold qCompactX;rw[qRatioP_eval _ _ (Ioo_subset_Icc_self X)];rfl
  · dsimp only[Function.comp_apply];rw[show deriv (qCompactX (a b) (y b).1) (u b)=_ from ((qRed_diff W.1).hasDerivAt.fun_mul D).deriv,qRatioP_eval _ _ (Ioo_subset_Icc_self W)];dsimp only[t];ring
lemma qUAR_param {R:ℝ→ℝ}{b d r:ℝ}(D:HasDerivAt R d b)(A:0<R b)(P:0<r):
    HasDerivAt (fun x=>qUAR (R x) r) (2*qUAR (R b) r*d/(R b)) b:=by
  apply ((D.div_const r).fun_pow 2).congr_deriv;change 2*(R b/r)^(2-1)*(d/r)=2*(R b/r)^2*d/(R b);norm_num;field_simp[A.ne',P.ne'] <;> ring
def qSourcePower (R:ℝ):ℝ:=R^(3/2:ℝ)
lemma qSourcePower_param {R:ℝ→ℝ}{b d:ℝ}(D:HasDerivAt R d b)(A:0<R b):
    HasDerivAt (fun x=>qSourcePower (R x)) ((3/2:ℝ)*(R b)^(3/2-1:ℝ)*d) b:=by
  apply ((Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (Or.inl A.ne')).comp b D).congr_deriv;ring
lemma qFamilyX_jet {R a:ℝ→ℝ}{y:ℝ→QSY}{b d r:ℝ}{dk:QProfile}(D:HasDerivAt R d b)(A:0<R b)(B:R b<r)
    (K:HasDerivAt (fun x=>qRatioP (a x) (y x)) dk b):
    let t:=qUAR (R b) r;let z:=(y b).1;let p:=qSourcePower (R b);let dp:=(3/2:ℝ)*(R b)^(3/2-1:ℝ)*d
    HasDerivAt (fun x=>qRadBF (qPull (R x) (qHairField (a x) (y x).1)) r)
      (dp*qCompactX (a b) z t+p*(qRed t*qEvaluate dk t-(d/(R b))*qCompactY (a b) z t)) b:=by
  let t:=qUAR (R b) r;let z:=(y b).1;have P:=A.trans B;have T:=qUAR_param D A P
  have X:=qCXR_deriv K T (qUAR_mem A B);have R1:=qSourcePower_param D A
  apply ((R1.fun_mul X).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards[D.continuousAt.eventually (Ioi_mem_nhds A)] with x U using qBF_X_coord U P (a x) (y x).1
  · unfold qCompactY;ring
#print axioms qFamilyX_jet
end
end AdS4CFT3.Scalar.Thermal
