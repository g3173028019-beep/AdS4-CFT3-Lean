import AdS4CFT3.ThermalQuotientFirstBF
/-! Both independent BF asymptotic coefficients and the metric
asymptotics required by the variational flux, now in fixed physical
areal radius for any genuine free-radius solution. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qBFAlpha (R a:ℝ):ℝ:=R^(3/2:ℝ)*a
def qBFBeta (R μ a:ℝ)(z:QProfile):ℝ:=R^(3/2:ℝ)*(a*(3*Real.log 2-Real.log (R/μ))+qHairP a z 0)
lemma qPhysical_BF_data {R μ:ℝ}(A:0<R)(U:0<μ)(a:ℝ)(z:QProfile):
    let φ:=qPull R (qHairField a z)
    Tendsto (fun r=>qRadBF φ r-qBFAlpha R a*qRadLog μ r) atTop (𝓝 (qBFBeta R μ a z)) ∧
    Tendsto (fun r=>qRadLog μ r*(qRadBFY φ r-qBFAlpha R a)) atTop (𝓝 0):=by
  let ℓ:=Real.log (R/μ);have T:=qUAR_to_UV A
  constructor
  · have H:=((qCX_trace a ℓ z).const_mul (R^(3/2:ℝ))).comp T;apply H.congr'
    filter_upwards[eventually_gt_atTop (0:ℝ)] with r P
    change _=qRadBF (qPull R (qHairField a z)) r-qBFAlpha R a*qRadLog μ r;rw[qBF_X_coord A P,qLog_coord A U P];unfold qBFAlpha;dsimp[ℓ];ring
  · have H:=((actual_refined_BF_flux a ℓ z).const_mul (R^(3/2:ℝ))).comp T
    apply (show Tendsto (fun r=>R^(3/2:ℝ)*((qLarge (qUAR R r)+ℓ)*(qCompactY a z (qUAR R r)-a))) atTop (𝓝 0) by simpa only[mul_zero,Function.comp_def] using H).congr'
    filter_upwards[eventually_gt_atTop R] with r B;rw[qBF_Y_coord A B,qLog_coord A U (A.trans B),qBFAlpha];unfold ℓ;ring
lemma qLarge_sq_decay (ℓ:ℝ):Tendsto (fun u:ℝ=>u*(qLarge u+ℓ)^2) (𝓝[>]0) (𝓝 0):=by
  have W:Tendsto (fun u=>(qLarge u+ℓ)/qRed u) (𝓝[>]0) (𝓝 1):=by simpa only[inv_div,inv_one] using (qRed_over_offset ℓ).inv₀ one_ne_zero
  have S:Tendsto sqrt (𝓝[>]0) (𝓝 0):=by simpa using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have V:Tendsto qPosX (𝓝[>]0) (𝓝 0):=by unfold qPosX;simpa only[Real.sqrt_eq_rpow] using qQuarterRedSq
  apply (show Tendsto (fun u=>sqrt u*qPosX u*((qLarge u+ℓ)/qRed u)^2) (𝓝[>]0) (𝓝 0) by simpa using (S.mul V).mul (W.pow 2)).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;have P:0<u:=U;unfold qPosX
  field_simp[(qRed_positive P).ne'];linear_combination (norm:=ring_nf) ((qLarge u+ℓ)^2)*(Real.sq_sqrt P.le)
def qFreeKU (γ c:ℝ)(w:QSD):QProfile:=(c*16/9) • qB0P-(2:ℝ) • (w.1 • (qSqrtP*w.2.2)-γ • (qXP*qSP*qHSection w^2))
lemma qFreeK_ufactor (g γ c:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):qFreeK g γ c w e=(e:ℝ)*qFreeKU γ c w e:=by
  rw[qFreeK_eval g γ c w e U]
  change c*qShapeB e-2*(e:ℝ)*sqrt e*qMS γ w e=(e:ℝ)*(c*16/9*(9/(16*(1+sqrt e)))-2*(w.1*(sqrt e*w.2.2 e)-γ*(qPosX e*qSlopeExt e*qHSection w e^2)))
  rw[qShapeB,qPosX,qSlopeExt,if_neg U.ne'];unfold qMS;field_simp[show 1+sqrt (e:ℝ)≠0 by positivity] <;> ring
lemma qRelative_black {R:ℝ}(A:0<R)(g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y))(T:qShapeShift R=a^2*c){r:ℝ}(B:R<r):
    let u:=qUAR R r;let e:QInterval:=⟨u,Ioo_subset_Icc_self (qUAR_mem A B)⟩;let v:=qHairField a y.1;let m:=qAreaMass g γ (qShapeShift R) v
    qAF (qPhysM R m) r/r^2=(1-u)*(1+a^2*u*qFreeKU γ c (a^2,y) e):=by
  let u:=qUAR R r;let e:QInterval:=⟨u,Ioo_subset_Icc_self (qUAR_mem A B)⟩;let v:=qHairField a y.1;let m:=qAreaMass g γ (qShapeShift R) v
  have P:=A.trans B;have U:=qUAR_mem A B
  have E:=qArealBlackFlux A B m
  change sqrt u*qAF (qPhysM R m) r/R^2=qAreaP (qShapeShift R) u-2*u*m u at E
  have K:=qFree_Kmetric g γ a c Y U
  change qAreaP (a^2*c) u-2*u*qAreaMass g γ (a^2*c) v u=(1+a^2*qFreeK g γ c (a^2,y) e)*qP u at K
  rw[show m u=qAreaMass g γ (a^2*c) v u by dsimp[m];rw[T],T,K,qFreeK_ufactor g γ c _ e U.1,(qRadialFactors U.1).1,qUAR_sqrt A B] at E
  dsimp only;change qAF (qPhysM R m) r/r^2=(1-u)*(1+a^2*u*qFreeKU γ c (a^2,y) e)
  field_simp[A.ne',P.ne'] at E ⊢
  change qAF (qPhysM R m) r=r^2*(1+a^2*u*qFreeKU γ c (a^2,y) e)*(1-u) at E;linear_combination E
lemma qPhysical_metric_BF {R μ:ℝ}(A:0<R)(V:0<μ)(g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y))(T:qShapeShift R=a^2*c):
    let v:=qHairField a y.1;let m:=qAreaMass g γ (qShapeShift R) v
    Tendsto (qPull R (qSolvedLapse γ v)) atTop (𝓝 0) ∧ Tendsto (fun r=>(qAF (qPhysM R m) r/r^2-1)*(qRadLog μ r)^2) atTop (𝓝 0):=by
  let v:=qHairField a y.1;let m:=qAreaMass g γ (qShapeShift R) v;let ℓ:=Real.log (R/μ);let k:=qFreeKU γ c (a^2,y)
  have S:=qUAR_to_UV A
  constructor
  · have L:=(qSolvedLapse_cont (qFromRatio_seed (qHairH_reg a y.1)) γ) 0 (left_mem_Icc.mpr zero_le_one)
    rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qSolvedLapse γ (qFromRatio (qHairH a y.1)) 0=0 by simp[qSolvedLapse]] at L
    exact (L.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).comp S
  · have D:=qLarge_sq_decay ℓ
    have C:Continuous (fun u:ℝ=>(1-u)*a^2*qEvaluate k u-1):=(((continuous_const.sub continuous_id).mul continuous_const).mul (qEvaluate_cont k)).sub continuous_const
    have H:=(D.mul ((C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))).comp S
    apply (show Tendsto (fun r=>(qUAR R r*(qLarge (qUAR R r)+ℓ)^2)*((1-qUAR R r)*a^2*qEvaluate k (qUAR R r)-1)) atTop (𝓝 0) by simpa only[zero_mul,Function.comp_def] using H).congr'
    filter_upwards[eventually_gt_atTop R] with r B
    rw[qRelative_black A g γ a c Y T B,qLog_coord A V (A.trans B),qEvalP_at _ (Ioo_subset_Icc_self (qUAR_mem A B))];unfold k ℓ;ring
#print axioms qPhysical_BF_data
#print axioms qPhysical_metric_BF
end
end AdS4CFT3.Scalar.Thermal
