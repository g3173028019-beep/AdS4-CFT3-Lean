import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripPolar
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
/-!
The genuine incoming branch at any half-strip frequency has an
analytic real-radius extension at the future horizon. Its exact
Darboux partner has the same analytic tip, without a cutoff on
the oscillation scale.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux Polar

lemma incoming_radial_field_holomorphic {a K c:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈incomingHalfStrip a):DifferentiableOn ℂ (frobField a K c s H)
      (ball (0:ℂ) (frobRadius a K c)):=by
  unfold frobField
  exact Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 0)
    (fun n=>(frob_term_radial_holomorphic a K c s H n).differentiableOn)
    isOpen_ball (fun n x X=>incoming_term_bound hot S (frob_radial_ball_norm X) n)

lemma incoming_radial_first_holomorphic {a K c:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈incomingHalfStrip a):DifferentiableOn ℂ (frobFirst a K c s H)
      (ball (0:ℂ) (frobRadius a K c)):=by
  unfold frobFirst
  exact Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 1)
    (fun n=>(frob_first_term_radial_holomorphic a K c s H n).differentiableOn)
    isOpen_ball (fun n x X=>incoming_first_bound hot S (frob_radial_ball_norm X) n)

lemma incoming_tip_field_real_analytic {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a):
    AnalyticAt ℝ (fun u:ℝ=>frobField a K c s 1 ((1-u:ℝ):ℂ)) 1:=by
  have Z:(0:ℂ)∈ball (0:ℂ) (frobRadius a K c):=mem_ball_self (frobRadius_pos hot K c)
  have A:AnalyticAt ℂ (frobField a K c s 1) 0:=
    (incoming_radial_field_holomorphic hot S).analyticOnNhd isOpen_ball 0 Z
  have C:AnalyticAt ℝ (fun u:ℝ=>((1-u:ℝ):ℂ)) 1:=by
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have H:AnalyticAt ℝ (frobField a K c s 1) (((1-1:ℝ):ℂ)):=by
    simpa using A.restrictScalars (𝕜:=ℝ)
  exact H.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C

lemma incoming_tip_slope_real_analytic {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a):
    AnalyticAt ℝ (fun u:ℝ=> -frobFirst a K c s 1 ((1-u:ℝ):ℂ)) 1:=by
  have Z:(0:ℂ)∈ball (0:ℂ) (frobRadius a K c):=mem_ball_self (frobRadius_pos hot K c)
  have A:AnalyticAt ℂ (frobFirst a K c s 1) 0:=
    (incoming_radial_first_holomorphic hot S).analyticOnNhd isOpen_ball 0 Z
  have C:AnalyticAt ℝ (fun u:ℝ=>((1-u:ℝ):ℂ)) 1:=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have H:AnalyticAt ℝ (frobFirst a K c s 1) (((1-1:ℝ):ℂ)):=by
    simpa using A.restrictScalars (𝕜:=ℝ)
  exact (H.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C).neg

theorem incoming_polar_local_tip_analytic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (R:rootEq a K c)
    {s:ℂ} (S0:s∈incomingHalfStrip a):
    AnalyticAt ℝ (polarLocalTip a K c s) 1:=by
  have Dh:=denom_positive ha.le hot.le K0 R (show (1:ℝ)∈Icc 0 1 by norm_num)
  have D:denom K c 1≠0:=(Dh.1.trans_le Dh.2).ne'
  have F:AnalyticAt ℝ (f a) 1:=by unfold f;fun_prop
  have G:AnalyticAt ℝ (denom K c) 1:=by unfold denom;fun_prop
  have Sr:AnalyticAt ℝ (Polar.S a K c) 1:=(analyticAt_const.mul F).div G D
  have Wc:AnalyticAt ℝ (HotDarboux.W a K c) 1:=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add Sr)
  have Fc:AnalyticAt ℝ (fun u:ℝ=>(f a u:ℂ)) 1:=(Complex.ofRealCLM.analyticAt _).comp F
  have Y:=incoming_tip_field_real_analytic (K:=K) (c:=c) hot S0
  have Q:=incoming_tip_slope_real_analytic (K:=K) (c:=c) hot S0
  exact ((Wc.add analyticAt_const).mul Y).sub (Fc.mul Q)

theorem actual_incoming_polar_tip_extension {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) {p:FrobParameter} (P:p.2.2∈A.incomingDomain p.1 p.2.1)
    (A0:0<a) (K0:0<p.1) (R:rootEq a p.1 p.2.1):
    AnalyticAt ℝ (polarLocalTip a p.1 p.2.1 p.2.2) 1∧
    EqOn (partnerY a p.1 p.2.1 p.2.2 (A.Y p) (A.D p))
      (polarLocalTip a p.1 p.2.1 p.2.2) (Icc (1-A.r) 1):=by
  refine ⟨incoming_polar_local_tip_analytic A0 hot K0 R (incoming_open_mem P.2.1),?_⟩
  intro u U
  have L:1-u≤A.r:=by linarith [U.1]
  have E:=A.Y_local p L
  have F:A.D p u= -frobFirst a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ):=by
    unfold CrossingChart.D reverseSlope gluedHorizonSlope
    rw [joinRadial_eq_left L]
    rfl
  unfold polarLocalTip partnerY
  rw [E,F]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
