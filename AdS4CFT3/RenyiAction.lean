import AdS4CFT3.RenyiSaddle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Euclidean Einstein–Maxwell action: bulk, Gibbons–Hawking and counterterms
The boundary regulator is not identified with its limit. The curvature of
the boundary S¹×H² is −2/R². All densities are initially per unit time and
hyperbolic volume, in the common units L²/(8πG). -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set MeasureTheory
open scoped Topology
def bulk (Q H R:ℝ):=∫r in H..R,3*r^2+Q^2/r^2
def ghy (M Q R:ℝ):= -sqrt (f M Q R)*deriv (fun r=>r^2*sqrt (f M Q r)) R
def ct (M Q R:ℝ):=(2*R^2-1)*sqrt (f M Q R)
def regulated (M Q H R:ℝ):=bulk Q H R+ghy M Q R+ct M Q R
lemma primitive (Q:ℝ){r:ℝ}(hr:0<r):HasDerivAt (fun x:ℝ=>x^3-Q^2/x) (3*r^2+Q^2/r^2) r:=by
  apply (((hasDerivAt_id' r).fun_pow 3).fun_sub ((hasDerivAt_const r (Q^2)).fun_div (hasDerivAt_id' r) hr.ne')).congr_deriv
  push_cast;ring
lemma bulk_eval (Q:ℝ){H R:ℝ}(hH:0<H)(hR:H≤R):bulk Q H R=R^3-H^3+Q^2/H-Q^2/R:=by
  have hc:ContinuousOn (fun r:ℝ=>3*r^2+Q^2/r^2) (uIcc H R):=by
    intro r hr;have hp:0<r:=hH.trans_le ((uIcc_of_le hR ▸ hr).1)
    fun_prop (disch:=positivity)
  unfold bulk;rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>primitive Q (hH.trans_le ((uIcc_of_le hR ▸ hr).1))) hc.intervalIntegrable];ring
lemma ghy_eval (M Q:ℝ){R:ℝ}(hR:0<R)(hF:0<f M Q R):ghy M Q R= -(2*R*f M Q R+R^2*fp M Q R/2):=by
  have hd:=((hasDerivAt_id' R).fun_pow 2).fun_mul ((f_deriv M Q hR.ne').sqrt hF.ne')
  unfold ghy;rw [hd.deriv];calc
    _ = -(2*R*sqrt (f M Q R)^2+R^2*fp M Q R/2):=by field_simp [(sqrt_pos.mpr hF).ne'] <;> ring
    _ = _ :=by rw [sq_sqrt hF.le]
def rad(M Q u:ℝ):=1-u^2-2*M*u^3-Q^2*u^4
def den(M Q u:ℝ):=(2-u^2)*sqrt (rad M Q u)+(2-2*u^2-2*M*u^3)
def pol(M Q u:ℝ):=1-4*Q^2+(4*Q^2-1-4*M^2)*u^2-2*M*u^3-Q^2*u^4
def err(M Q u:ℝ):=u*pol M Q u/den M Q u
lemma rationalize (M Q:ℝ){u:ℝ}(hu:u≠0)(hR:0≤rad M Q u)(hD:den M Q u≠0):
    ((2-u^2)*sqrt (rad M Q u)-(2-2*u^2-2*M*u^3))/u^3=err M Q u:=by
  unfold err;apply (div_eq_div_iff (pow_ne_zero 3 hu) hD).2
  calc
    _ = ((2-u^2)*sqrt (rad M Q u))^2-(2-2*u^2-2*M*u^3)^2:=by unfold den;ring
    _ = _ :=by rw [mul_pow,sq_sqrt hR];unfold rad pol;ring
lemma rad_at_cut (M Q:ℝ){R:ℝ}(hR:0<R):f M Q R=R^2*rad M Q (1/R):=by unfold f rad;field_simp <;> ring
lemma reduced (M Q:ℝ){H R:ℝ}(hH:0<H)(hR:H≤R)(hS:0<rad M Q (1/R))(hD:den M Q (1/R)≠0):
    regulated M Q H R=(-H^3+M+Q^2/H)+err M Q (1/R):=by
  have hp:=hH.trans_le hR
  have hf:0<f M Q R:=by rw [rad_at_cut M Q hp];positivity
  have hs:sqrt (f M Q R)=R*sqrt (rad M Q (1/R)):=by rw [rad_at_cut M Q hp,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
  rw [regulated,bulk_eval Q hH hR,ghy_eval M Q hp hf,←rationalize M Q (one_div_ne_zero hp.ne') hS.le hD]
  unfold ct;rw [hs];unfold f fp;field_simp [hp.ne'];ring
lemma cutoff_limit (M Q:ℝ){H:ℝ}(hH:0<H):
    Tendsto (regulated M Q H) atTop (𝓝 (-H^3+M+Q^2/H)):=by
  have hi:Tendsto (fun R:ℝ=>1/R) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hrad:Continuous (rad M Q):=by unfold rad;fun_prop
  have hden:Continuous (den M Q):=by unfold den;fun_prop
  have hs:Tendsto (fun R:ℝ=>rad M Q (1/R)) atTop (𝓝 1):=by
    have e:rad M Q 0=1:=by norm_num [rad]
    simpa only [e,Function.comp_def] using hrad.continuousAt.tendsto.comp hi
  have hd:Tendsto (fun R:ℝ=>den M Q (1/R)) atTop (𝓝 4):=by
    have e:den M Q 0=4:=by norm_num [den,rad]
    simpa only [e,Function.comp_def] using hden.continuousAt.tendsto.comp hi
  have hErr:ContinuousAt (err M Q) 0:=by unfold err pol;fun_prop (disch:=norm_num [den,rad])
  have he:Tendsto (fun R:ℝ=>err M Q (1/R)) atTop (𝓝 0):=by
    have e:err M Q 0=0:=by simp [err]
    simpa only [e,Function.comp_def] using hErr.tendsto.comp hi
  have h:=he.const_add (-H^3+M+Q^2/H);rw [add_zero] at h
  apply h.congr';filter_upwards [eventually_ge_atTop H,hs.eventually_const_lt zero_lt_one,hd.eventually_ne (by norm_num:(4:ℝ)≠0)] with R hR hS hD
  exact (reduced M Q hH hR hS hD).symm
end AdS4CFT3.Renyi
