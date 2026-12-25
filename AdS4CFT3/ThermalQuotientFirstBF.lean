import AdS4CFT3.ThermalQuotientFirstHorizon
import AdS4CFT3.ThermalQuotientFixedThermalCurve
/-! The refined BF flux assumption needed for a finite variational
charge actually follows for the reconstructed finite-amplitude fields.
The separate two order-1/log terms cancel; a mere leading asymptotic
bound for the mode or its derivative would not suffice. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
def qCompactX (a:ℝ)(z:QProfile)(u:ℝ):ℝ:=qRed u*qHairH a z u
def qCompactY (a:ℝ)(z:QProfile)(u:ℝ):ℝ:= -2*u*deriv (qCompactX a z) u
lemma qH_compact_limit (a:ℝ)(z:QProfile):Tendsto (qHairH a z) (𝓝[>]0) (𝓝 a):=by
  have C:=(qHairH_reg a z).hcont 0 (left_mem_Icc.mpr zero_le_one)
  rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,qHairH_zero] at C
  exact C.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
lemma qH_compact_next (a:ℝ)(z:QProfile):Tendsto (fun u=>qRed u*(qHairH a z u-a)) (𝓝[>]0) (𝓝 (qHairP a z 0)):=by
  have D:=qWG_response (qEvaluate_cont (qPSolve z)).continuousOn (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)
  have I:(∫x in Ioo (0:ℝ) 1,qUnit x)=1:=by rw[←qTailAvg_zero];exact qUnit_avg _
  rw[I,mul_one] at D;apply (D.const_mul (a^3)).congr';filter_upwards with u;unfold qHairH qHExt;ring
lemma qCY_exact (a:ℝ)(z:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):qRed u*(qCompactY a z u-a)=
    -2*((u*deriv qRed u+1/2)*qRed u)*qHairH a z u+qRed u*(qHairH a z u-a)-qHairP a z u:=by
  have R:=qHairH_reg a z
  have D:=((qRed_diff U.1).hasDerivAt.fun_mul (R.jet u ⟨U.1,U.2.le⟩)).deriv
  change deriv (qCompactX a z) u=_ at D
  unfold qCompactY;rw[D];field_simp[U.1.ne',(qRed_positive U.1).ne'] <;> ring
theorem actual_refined_BF_flux (a ℓ:ℝ)(z:QProfile):
    Tendsto (fun u=>(qLarge u+ℓ)*(qCompactY a z u-a)) (𝓝[>]0) (𝓝 0):=by
  have P:Tendsto (qHairP a z) (𝓝[>]0) (𝓝 (qHairP a z 0)):=by
    exact (continuous_const.mul (qEvaluate_cont _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:=(((qFlux_error_refined.const_mul (-2:ℝ)).mul (qH_compact_limit a z)).add (qH_compact_next a z)).sub P
  have M:Tendsto (fun u=>qRed u*(qCompactY a z u-a)) (𝓝[>]0) (𝓝 0):=by
    apply (show Tendsto (fun u=> -2*((u*deriv qRed u+1/2)*qRed u)*qHairH a z u+qRed u*(qHairH a z u-a)-qHairP a z u) (𝓝[>]0) (𝓝 0) by simpa only[mul_zero,zero_mul,zero_add,sub_self] using D).congr'
    filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U using (qCY_exact a z U).symm
  have W:Tendsto (fun u=>(qLarge u+ℓ)/qRed u) (𝓝[>]0) (𝓝 1):=by simpa only[inv_div,inv_one] using (qRed_over_offset ℓ).inv₀ one_ne_zero
  apply (show Tendsto (fun u=>(qLarge u+ℓ)/qRed u*(qRed u*(qCompactY a z u-a))) (𝓝[>]0) (𝓝 0) by simpa using W.mul M).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;field_simp[(qRed_positive (show 0<u from U)).ne']
lemma qCX_trace (a ℓ:ℝ)(z:QProfile):
    Tendsto (fun u=>qCompactX a z u-a*(qLarge u+ℓ)) (𝓝[>]0) (𝓝 (a*(3*Real.log 2-ℓ)+qHairP a z 0)):=by
  have T:Tendsto (fun u=>qRed u-qLarge u) (𝓝[>]0) (𝓝 (3*Real.log 2)):=by simpa[qLarge,neg_div,sub_neg_eq_add] using qRed_trace
  apply (((T.sub_const ℓ).const_mul a).add (qH_compact_next a z)).congr';filter_upwards with u;unfold qCompactX;ring
lemma qUAR_to_UV {R:ℝ}(A:0<R):Tendsto (qUAR R) atTop (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have T:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul R).pow 2;change Tendsto (fun r:ℝ=>(R/r)^2) atTop (𝓝 0);simpa[div_eq_mul_inv] using T
  · filter_upwards[eventually_gt_atTop (0:ℝ)] with r P using sq_pos_of_pos (div_pos A P)
lemma qLog_coord {R μ r:ℝ}(A:0<R)(M:0<μ)(P:0<r):qRadLog μ r=qLarge (qUAR R r)+Real.log (R/μ):=by
  unfold qRadLog qLarge qUAR;rw[Real.log_div P.ne' M.ne',Real.log_pow,Real.log_div A.ne' P.ne',Real.log_div A.ne' M.ne'];push_cast;ring
lemma qWeight_coord {R r:ℝ}(A:0<R)(P:0<r):r^(3/2:ℝ)*(qUAR R r)^(3/4:ℝ)=R^(3/2:ℝ):=by
  rw[qUAR,←Real.rpow_natCast_mul (div_pos A P).le,show ((2:ℕ):ℝ)*(3/4)=3/2 by norm_num,Real.div_rpow A.le P.le];field_simp[(Real.rpow_pos_of_pos P (3/2:ℝ)).ne']
lemma qBF_X_coord {R r:ℝ}(A:0<R)(P:0<r)(a:ℝ)(z:QProfile):
    qRadBF (qPull R (qHairField a z)) r=R^(3/2:ℝ)*qCompactX a z (qUAR R r):=by
  unfold qRadBF qPull qHairField qFromRatio qStatic qCompactX;linear_combination (qRed (qUAR R r)*qHairH a z (qUAR R r))*(qWeight_coord A P)
lemma qBFY_jet {r:ℝ}(P:0<r){v:ℝ→ℝ}(D:DifferentiableAt ℝ v r):HasDerivAt (qRadBF v) (qRadBFY v r/r) r:=by
  apply ((Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (Or.inl P.ne')).fun_mul D.hasDerivAt).congr_deriv
  have X:r^(3/2-1:ℝ)*r=r^(3/2:ℝ):=by rw[←Real.rpow_add_one P.ne'];norm_num
  unfold qRadBFY qRadBF;field_simp[P.ne'];linear_combination (norm:=ring_nf) 3*(v r)*X
lemma qBF_Y_coord {R r:ℝ}(A:0<R)(B:R<r)(a:ℝ)(z:QProfile):
    qRadBFY (qPull R (qHairField a z)) r=R^(3/2:ℝ)*qCompactY a z (qUAR R r):=by
  let u:=qUAR R r;have U:=qUAR_mem A B;have P:=A.trans B
  have H:=qHairH_reg a z
  have V:=(qPull_jet P.ne' (qFromRatio_jet H ⟨U.1,U.2.le⟩)).differentiableAt
  have D:DifferentiableAt ℝ (qCompactX a z) u:=(qRed_diff U.1).mul (H.jet u ⟨U.1,U.2.le⟩).differentiableAt
  have F:=(qPull_jet P.ne' D.hasDerivAt).const_mul (R^(3/2:ℝ))
  have E:qRadBF (qPull R (qHairField a z))=ᶠ[𝓝 r](fun x=>R^(3/2:ℝ)*qPull R (qCompactX a z) x):=by
    filter_upwards[Ioi_mem_nhds P] with x X using qBF_X_coord A X a z
  have G:=(qBFY_jet P V).unique (F.congr_of_eventuallyEq E)
  change qRadBFY (qPull R (qHairField a z)) r/r=R^(3/2:ℝ)*(deriv (qCompactX a z) u*qUDr R r) at G
  rw[qUDr] at G;change qRadBFY _ r=R^(3/2:ℝ)*(-2*u*deriv (qCompactX a z) u)
  field_simp[P.ne'] at G;linear_combination G
#print axioms actual_refined_BF_flux
#print axioms qBF_Y_coord
end
end AdS4CFT3.Scalar.Thermal
