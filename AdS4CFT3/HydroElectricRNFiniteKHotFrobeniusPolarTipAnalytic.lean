import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCrossingChartMoments
import AdS4CFT3.HydroElectricRNFiniteKHotDynamicDarboux
/-!
# Real-analytic true polar Darboux branch through the future horizon
The axial horizon field and its slope are complex analytic
in the local inverse radius. The Darboux transformation
uses only real-analytic coefficients with nonvanishing
physical denominator K+c at the horizon. Consequently the
actual continued polar field agrees near the future tip
with a genuine real-analytic function, including damped
quasinormal frequencies. This is the needed starting point
for continuing fourth radial metric jets without causality.
-/
noncomputable section
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux Polar

lemma frob_tip_field_real_analytic {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a):
    AnalyticAt ℝ (fun u:ℝ=>frobField a K c s 1 ((1-u:ℝ):ℂ)) 1:=by
  have Z:(0:ℂ)∈ball (0:ℂ) (frobRadius a K c):=mem_ball_self (frobRadius_pos hot K c)
  have A:AnalyticAt ℂ (frobField a K c s 1) 0:=
    (frob_field_radial_holomorphic hot S).analyticOnNhd isOpen_ball 0 Z
  have C:AnalyticAt ℝ (fun u:ℝ=>((1-u:ℝ):ℂ)) 1:=by
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have H:AnalyticAt ℝ (frobField a K c s 1) (((1-1:ℝ):ℂ)):=by
    simpa using A.restrictScalars (𝕜:=ℝ)
  exact H.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C

lemma frob_tip_slope_real_analytic {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a):
    AnalyticAt ℝ (fun u:ℝ=> -frobFirst a K c s 1 ((1-u:ℝ):ℂ)) 1:=by
  have Z:(0:ℂ)∈ball (0:ℂ) (frobRadius a K c):=mem_ball_self (frobRadius_pos hot K c)
  have A:AnalyticAt ℂ (frobFirst a K c s 1) 0:=
    (frob_first_radial_holomorphic hot S).analyticOnNhd isOpen_ball 0 Z
  have C:AnalyticAt ℝ (fun u:ℝ=>((1-u:ℝ):ℂ)) 1:=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have H:AnalyticAt ℝ (frobFirst a K c s 1) (((1-1:ℝ):ℂ)):=by
    simpa using A.restrictScalars (𝕜:=ℝ)
  exact (H.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C).neg

def polarLocalTip (a K c:ℝ) (s:ℂ) (u:ℝ):ℂ:=
  partnerY a K c s
    (fun v:ℝ=>frobField a K c s 1 ((1-v:ℝ):ℂ))
    (fun v:ℝ=> -frobFirst a K c s 1 ((1-v:ℝ):ℂ)) u

theorem polar_local_tip_analytic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (R:rootEq a K c)
    {s:ℂ} (S0:s∈frobDisk a):
    AnalyticAt ℝ (polarLocalTip a K c s) 1:=by
  have Dh:=denom_positive ha.le hot.le K0 R (show (1:ℝ)∈Icc 0 1 by norm_num)
  have D:denom K c 1≠0:=(Dh.1.trans_le Dh.2).ne'
  have F:AnalyticAt ℝ (f a) 1:=by unfold f;fun_prop
  have G:AnalyticAt ℝ (denom K c) 1:=by unfold denom;fun_prop
  have Sr:AnalyticAt ℝ (Polar.S a K c) 1:=(analyticAt_const.mul F).div G D
  have Wc:AnalyticAt ℝ (HotDarboux.W a K c) 1:=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add Sr)
  have Fc:AnalyticAt ℝ (fun u:ℝ=>(f a u:ℂ)) 1:=(Complex.ofRealCLM.analyticAt _).comp F
  have Y:=frob_tip_field_real_analytic (K:=K) (c:=c) hot S0
  have Q:=frob_tip_slope_real_analytic (K:=K) (c:=c) hot S0
  exact ((Wc.add analyticAt_const).mul Y).sub (Fc.mul Q)

theorem actual_chart_polar_tip_extension {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) {p:FrobParameter} (P:p∈A.domain)
    (A0:0<a) (K0:0<p.1) (R:rootEq a p.1 p.2.1):
    AnalyticAt ℝ (polarLocalTip a p.1 p.2.1 p.2.2) 1∧
    EqOn (partnerY a p.1 p.2.1 p.2.2 (A.Y p) (A.D p))
      (polarLocalTip a p.1 p.2.1 p.2.2) (Icc (1-A.r) 1):=by
  refine ⟨polar_local_tip_analytic A0 hot K0 R P.1.1,?_⟩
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
