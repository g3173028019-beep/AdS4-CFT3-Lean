import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSpecialTipFrequencyDeriv
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedPhysical
/-!
# Genuine canonical fourth radial jets at the removed Darboux zero

Evaluation of the Banach divided difference is the actual
frequency derivative of the local polar tip. The two differentiated
axial horizon sums are holomorphic in complex x by Cauchy
majorants; their Darboux combination therefore gives a genuine
real-analytic tip of the unit-horizon polar field at s=−b.
Its exact regular equation fixes the same canonical C⁴ jets
as the nonexceptional fields at arbitrary frequency.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Metric Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def specialPolarTipDerivative (a K c:ℝ) (s:ℂ) (u:ℝ):ℂ:=
  frobField a K c s 1 ((1-u:ℝ):ℂ)+
  (W a K c u+s)*deriv (fun z=>frobField a K c z 1 ((1-u:ℝ):ℂ)) s+
    (f a u:ℂ)*deriv (fun z=>frobFirst a K c z 1 ((1-u:ℝ):ℂ)) s

lemma frequency_derivative_tip_real_analytic {a K c:ℝ} (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℝ (fun u:ℝ=>deriv (fun z=>frobField a K c z 1 ((1-u:ℝ):ℂ)) s) 1 ∧
      AnalyticAt ℝ (fun u:ℝ=>deriv (fun z=>frobFirst a K c z 1 ((1-u:ℝ):ℂ)) s) 1 := by
  have C:AnalyticAt ℝ (fun u:ℝ=>((1-u:ℝ):ℂ)) 1:=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have A:AnalyticAt ℝ (fun x=>deriv (fun z=>frobField a K c z 1 x) s) (((1-1:ℝ):ℂ)):=by
    simpa using (incoming_field_frequency_deriv_radial_analytic (K:=K) (c:=c) hot S).restrictScalars (𝕜:=ℝ)
  have B:AnalyticAt ℝ (fun x=>deriv (fun z=>frobFirst a K c z 1 x) s) (((1-1:ℝ):ℂ)):=by
    simpa using (incoming_first_frequency_deriv_radial_analytic (K:=K) (c:=c) hot S).restrictScalars (𝕜:=ℝ)
  exact ⟨A.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C,B.comp (f:=fun u:ℝ=>((1-u:ℝ):ℂ)) C⟩

lemma special_polar_tip_derivative_analytic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℝ (specialPolarTipDerivative a K c s) 1:=by
  have Dh:=denom_positive ha.le hot.le K0 Rt (show (1:ℝ)∈Icc 0 1 by norm_num)
  have D:denom K c 1≠0:=(Dh.1.trans_le Dh.2).ne'
  have F:AnalyticAt ℝ (f a) 1:=by unfold f;fun_prop
  have G:AnalyticAt ℝ (denom K c) 1:=by unfold denom;fun_prop
  have Sr:AnalyticAt ℝ (Polar.S a K c) 1:=(analyticAt_const.mul F).div G D
  have Wc:AnalyticAt ℝ (W a K c) 1:=(Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add Sr)
  have Fc:AnalyticAt ℝ (fun u:ℝ=>(f a u:ℂ)) 1:=(Complex.ofRealCLM.analyticAt _).comp F
  have Y:=incoming_tip_field_real_analytic (K:=K) (c:=c) hot (incoming_open_mem S)
  obtain ⟨A,B⟩:=frequency_derivative_tip_real_analytic (K:=K) (c:=c) hot S
  exact (Y.add ((Wc.add analyticAt_const).mul A)).add (Fc.mul B)

lemma special_tip_parameter_derivative_value {a K c:ℝ} (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a) {u:ℝ} (X:‖((1-u:ℝ):ℂ)‖≤frobRadius a K c):
    deriv (fun z=>polarLocalTip a K c z u) s=specialPolarTipDerivative a K c s u:=by
  let x:ℂ:=((1-u:ℝ):ℂ)
  have Y:AnalyticAt ℂ (fun z=>frobField a K c z 1 x) s:=
    incoming_analyticAt_of_differentiableOn (incoming_field_holomorphic hot X) S
  have D:AnalyticAt ℂ (fun z=>frobFirst a K c z 1 x) s:=
    incoming_analyticAt_of_differentiableOn (incoming_first_holomorphic hot X) S
  have B:HasDerivAt (fun z=>W a K c u+z) 1 s:=(hasDerivAt_id' s).const_add _
  have R:HasDerivAt (fun z=>(W a K c u+z)*frobField a K c z 1 x+
      (f a u:ℂ)*frobFirst a K c z 1 x)
      (specialPolarTipDerivative a K c s u) s:=by
    apply ((B.mul Y.differentiableAt.hasDerivAt).add (D.differentiableAt.hasDerivAt.const_mul _)).congr_deriv
    unfold specialPolarTipDerivative x
    ring
  have E:(fun z=>polarLocalTip a K c z u)=(fun z=>(W a K c u+z)*frobField a K c z 1 x+
      (f a u:ℂ)*frobFirst a K c z 1 x):=by
    funext z
    unfold polarLocalTip partnerY x
    ring
  rw [E,R.deriv]


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
