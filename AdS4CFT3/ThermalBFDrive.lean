import AdS4CFT3.ThermalBFTimeResponse
import AdS4CFT3.ThermalBFQuasinormal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Group.Integral

/-! The causal logarithmic response driven by a boundary history. Its
frequency multiplier is exactly the bulk retarded transfer; after switch-off
the local scheme subtraction disappears and the signal is an ordinary
integral of the history against the separated retarded impulse. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bfImpulse (k t:ℝ):ℝ:=Real.cos (k*t)/Real.sinh t
def bfDriveDensity (k:ℝ)(J:ℝ→ℂ)(t r:ℝ):ℂ:=((Real.cos (k*r):ℂ)*J (t-r)-(Real.exp (-r):ℂ)*J t)/(Real.sinh r:ℂ)
def bfDrive (k μ:ℝ)(J:ℝ→ℂ)(t:ℝ):ℂ:=(Real.log μ:ℂ)*J t+∫r in Ioi (0:ℝ),bfDriveDensity k J t r
def bfAfter (k:ℝ)(F:ℝ→ℂ)(t:ℝ):ℂ:=∫u in Ici (0:ℝ),(bfImpulse k (t+u):ℂ)*F u
lemma bfDrive_phase_density (k:ℝ)(w:ℂ)(t r:ℝ):bfDriveDensity k (phase w) t r=phase w t*bfTimeKernel k w r:=by
  have E:phase w (t-r)=phase w t*Complex.exp (I*w*(r:ℂ)):=by unfold phase;rw[←Complex.exp_add];congr 1;push_cast;ring
  rw[bfDriveDensity,E,bfTimeKernel,bfTimeNumer];ring
theorem bf_driven_frequency (k μ:ℝ){w:ℂ}(W: -1<w.im)(t:ℝ):
    bfDrive k μ (phase w) t=phase w t*bfScheme k w μ:=by
  rw[bfDrive,(saturated_retarded_time k μ W).2]
  simp_rw[bfDrive_phase_density];rw[integral_const_mul];ring
theorem bf_switch_off (k μ:ℝ){J:ℝ→ℂ}(J0:∀v>0,J v=0){t:ℝ}(T:0<t):
    bfDrive k μ J t=bfAfter k (fun u=>J (-u)) t:=by
  rw[bfDrive,J0 t T,mul_zero,zero_add,bfAfter,←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ici]
  rw[←integral_add_left_eq_self (μ:=volume) ((Ioi (0:ℝ)).indicator (bfDriveDensity k J t)) t]
  apply integral_congr_ae;filter_upwards with u
  by_cases U:0≤u
  · have Q:0<t+u:=by linarith
    rw[Set.indicator_of_mem (show t+u∈Ioi (0:ℝ) from Q),Set.indicator_of_mem (show u∈Ici (0:ℝ) from U),bfDriveDensity,J0 t T,bfImpulse,Complex.ofReal_div,show t-(t+u)= -u by ring];ring
  · rw[Set.indicator_of_notMem (show u∉Ici (0:ℝ) from U)]
    by_cases Q:0<t+u
    · rw[Set.indicator_of_mem (show t+u∈Ioi (0:ℝ) from Q),bfDriveDensity,J0 t T,J0 (t-(t+u)) (by linarith [lt_of_not_ge U])];simp
    · exact Set.indicator_of_notMem (show t+u∉Ioi (0:ℝ) from Q) _
def bfRate (n:ℕ)(k:ℝ):ℂ:= -(2*(n:ℂ)+1)+I*(k:ℂ)
lemma bfRate_pole (n:ℕ)(k:ℝ):bfRate n k= -I*qnm n 0 (-k):=by unfold bfRate qnm;push_cast;linear_combination -(2*(n:ℂ)+1)*Complex.I_sq
def bfRingPair (n:ℕ)(k t:ℝ):ℂ:=Complex.exp (bfRate n k*(t:ℂ))+Complex.exp (bfRate n (-k)*(t:ℂ))
lemma bfRate_re (n:ℕ)(k:ℝ):(bfRate n k).re= -(2*(n:ℝ)+1):=by simp [bfRate,Complex.mul_re]
lemma bfRate_power (n:ℕ)(k t:ℝ):Complex.exp (bfRate n k*(t:ℂ))=(Real.exp (-(2*t)):ℂ)^n*((Real.exp (-t):ℂ)*Complex.exp (I*(k*t:ℝ))):=by
  have E:bfRate n k*(t:ℂ)=(n:ℂ)*(-(2*(t:ℂ)))+ (-(t:ℂ)+I*(k*t:ℝ)):=by unfold bfRate;push_cast;ring
  rw[E,Complex.exp_add,Complex.exp_add (-(t:ℂ)),Complex.exp_natCast_mul];push_cast;rfl
lemma bfRingPair_formula (n:ℕ)(k t:ℝ):bfRingPair n k t=(Real.exp (-(2*t)):ℂ)^n*(2*(Real.exp (-t):ℂ)*(Real.cos (k*t):ℂ)):=by
  rw[bfRingPair,bfRate_power,bfRate_power,show -k*t= -(k*t) by ring,Complex.ofReal_neg,Complex.ofReal_cos]
  have H:=Complex.two_cos ((k*t:ℝ):ℂ)
  simp only[mul_comm I ((k*t:ℝ):ℂ),mul_comm I (-((k*t:ℝ):ℂ))]
  linear_combination -((Real.exp (-(2*t)):ℂ)^n*(Real.exp (-t):ℂ))*H
lemma bf_impulse_partial (N:ℕ)(k:ℝ){t:ℝ}(T:0<t):
    ∑j∈Finset.range N,bfRingPair j k t=(1-(Real.exp (-(2*t)):ℂ)^N)*(bfImpulse k t:ℂ):=by
  let q:ℂ:=(Real.exp (-(2*t)):ℂ);let e:ℂ:=(Real.exp (-t):ℂ);let h:ℂ:=(Real.sinh t:ℂ)
  have P:h≠0:=Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr T).ne'
  have E:1-q=2*e*h:=by unfold q e h;exact_mod_cast bf_time_den t
  have Q:1-q≠0:=by rw[E];exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')) P
  simp_rw[bfRingPair_formula];rw[←Finset.sum_mul];change (∑j∈Finset.range N,q^j)*(2*e*(Real.cos (k*t):ℂ))=(1-q^N)*(bfImpulse k t:ℂ)
  rw[show (∑j∈Finset.range N,q^j)=(1-q^N)/(1-q) from (eq_div_iff Q).mpr (geom_sum_mul_neg _ _),E,bfImpulse,Complex.ofReal_div]
  change (1-q^N)/(2*e*h)*(2*e*_)=(1-q^N)*(_/h);field_simp[P,show e≠0 from Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'] <;> ring
#print axioms bf_driven_frequency
#print axioms bf_switch_off
end
end AdS4CFT3.Scalar.Thermal
