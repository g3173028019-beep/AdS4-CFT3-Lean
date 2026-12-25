import AdS4CFT3.ThermalQuotientFirstTransport
/-! Actual linearized boundary source of a moving-horizon family. The
dilation transport term at fixed r is present at every finite radius but
drops out of the logarithmic source variation at infinity. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
lemma qOffset_top (ℓ:ℝ):Tendsto (fun u=>qLarge u+ℓ) (𝓝[>]0) atTop:=by
  apply tendsto_atTop.mpr;intro b;filter_upwards[qLarge_top.eventually (eventually_ge_atTop (b-ℓ))] with u U;change b≤qLarge u+ℓ;linarith
lemma qCY_over_log (a ℓ:ℝ)(z:QProfile):Tendsto (fun u=>qCompactY a z u/(qLarge u+ℓ)) (𝓝[>]0) (𝓝 0):=by
  let L:=fun u=>qLarge u+ℓ
  have I:Tendsto (fun u=>(L u)⁻¹) (𝓝[>]0) (𝓝 0):=tendsto_inv_atTop_zero.comp (qOffset_top ℓ)
  have H:=((((actual_refined_BF_flux a ℓ z).mul I).add_const a).mul I)
  apply (show Tendsto (fun u=>(L u*(qCompactY a z u-a)*(L u)⁻¹+a)*(L u)⁻¹) (𝓝[>]0) (𝓝 0) by simpa only[mul_zero,zero_add] using H).congr'
  filter_upwards[(qOffset_top ℓ).eventually (eventually_ne_atTop 0)] with u N;change (L u*(qCompactY a z u-a)*(L u)⁻¹+a)*(L u)⁻¹=qCompactY a z u/L u;field_simp[show L u≠0 from N] <;> ring
def qScalarVary (R a:ℝ→ℝ)(y:ℝ→QSY)(b r:ℝ):ℝ:=deriv (fun x=>qPull (R x) (qHairField (a x) (y x).1) r) b
lemma qVar_eval {R a:ℝ→ℝ}{y:ℝ→QSY}{b d r:ℝ}{dk:QProfile}(D:HasDerivAt R d b)(A:0<R b)(B:R b<r)
    (K:HasDerivAt (fun x=>qRatioP (a x) (y x)) dk b):
    let t:=qUAR (R b) r;let z:=(y b).1;let p:=qSourcePower (R b);let dp:=(3/2:ℝ)*(R b)^(3/2-1:ℝ)*d
    qRadBF (qScalarVary R a y b) r=dp*qCompactX (a b) z t+p*(qRed t*qEvaluate dk t-d/(R b)*qCompactY (a b) z t):=by
  have P:=A.trans B;have N: r^(3/2:ℝ)≠0:=(Real.rpow_pos_of_pos P _).ne'
  have E:=qFamilyX_jet D A B K
  let t:=qUAR (R b) r;let z:=(y b).1;let p:=qSourcePower (R b);let dp:=(3/2:ℝ)*(R b)^(3/2-1:ℝ)*d
  let w:=dp*qCompactX (a b) z t+p*(qRed t*qEvaluate dk t-d/(R b)*qCompactY (a b) z t)
  have J:HasDerivAt (fun x=>qPull (R x) (qHairField (a x) (y x).1) r) (w/r^(3/2:ℝ)) b:=by
    apply (E.div_const (r^(3/2:ℝ))).congr_of_eventuallyEq
    filter_upwards with x;unfold qRadBF;field_simp[N]
  change r^(3/2:ℝ)*deriv (fun x=>qPull (R x) (qHairField (a x) (y x).1) r) b=w;rw[J.deriv];field_simp[N]
lemma qUV_tangent {a:ℝ→ℝ}{y:ℝ→QSY}{b da:ℝ}{dk:QProfile}(A:HasDerivAt a da b)(K:HasDerivAt (fun x=>qRatioP (a x) (y x)) dk b):qEvaluate dk 0=da:=by
  have J:=qEvUV.hasFDerivAt.comp_hasDerivAt b K
  have E:(fun x=>qEvUV (qRatioP (a x) (y x)))=ᶠ[𝓝 b] a:=Eventually.of_forall fun x=>qRatioP_uv _ _
  calc qEvaluate dk 0=qEvUV dk:=qEvaluate_apply dk qUZero
       _=da:=J.unique (A.congr_of_eventuallyEq E)
theorem actual_source_variation {R a:ℝ→ℝ}{y:ℝ→QSY}{b d da μ:ℝ}{dk:QProfile}(U:0<μ)(D:HasDerivAt R d b)(A:0<R b)
    (P:HasDerivAt a da b)(K:HasDerivAt (fun x=>qRatioP (a x) (y x)) dk b):
    Tendsto (fun r=>qRadBF (qScalarVary R a y b) r/qRadLog μ r) atTop
      (𝓝 (((3/2:ℝ)*(R b)^(3/2-1:ℝ)*d)*(a b)+qSourcePower (R b)*da)):=by
  let ℓ:=Real.log (R b/μ);let z:=(y b).1;let p:=qSourcePower (R b);let dp:=(3/2:ℝ)*(R b)^(3/2-1:ℝ)*d
  have W:=qRed_over_offset ℓ;have H:=qH_compact_limit (a b) z;have Y:=qCY_over_log (a b) ℓ z
  have X:Tendsto (qEvaluate dk) (𝓝[>]0) (𝓝 da):=by
    have J:=(qEvaluate_cont dk).continuousAt (x:=(0:ℝ)) |>.tendsto
    rw[qUV_tangent P K] at J;exact J.mono_left nhdsWithin_le_nhds
  have F:=(((W.mul H).const_mul dp).add (((W.mul X).sub (Y.const_mul (d/(R b)))).const_mul p)).comp (qUAR_to_UV A)
  apply (show Tendsto (fun r=>let t:=qUAR (R b) r;let L:=qLarge t+ℓ
    dp*(qRed t/L*qHairH (a b) z t)+p*(qRed t/L*qEvaluate dk t-d/(R b)*(qCompactY (a b) z t/L))) atTop (𝓝 (dp*(a b)+p*da)) by simpa only[Function.comp_def,one_mul,mul_zero,sub_zero] using F).congr'
  filter_upwards[eventually_gt_atTop (R b)] with r B
  rw[qVar_eval D A B K,qLog_coord A U (A.trans B)];dsimp only;unfold qCompactX ℓ dp p z;ring
#print axioms actual_source_variation
end
end AdS4CFT3.Scalar.Thermal
