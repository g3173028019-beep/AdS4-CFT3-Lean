import AdS4CFT3.ThermalBFPacketPhysical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A finite-norm calibration showing that the amplitude decay exp(-t)
is sharp: a past exponential pulse in an entire hyperbolic band has an
explicit, strictly positive limiting power. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def bfTestPulse (_k u:ℝ):ℂ:=(Real.exp (-u):ℂ)
lemma bfTest_mass (k:ℝ):bfHistoryMass (bfTestPulse k)=1:=by
  unfold bfHistoryMass bfTestPulse;rw[integral_Ici_eq_integral_Ioi];simp_rw[Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact integral_exp_neg_Ioi_zero
lemma bfTest_band (b:ℝ):BFHistoryBand bfTestPulse b 1:=by
  refine ⟨by unfold bfTestPulse;fun_prop,zero_le_one,?_,fun k _=>(bfTest_mass k).le⟩;intro k _
  have R:IntegrableOn (fun u:ℝ=>Real.exp (-u)) (Ici 0):=by rw[integrableOn_Ici_iff_integrableOn_Ioi];exact integrableOn_exp_neg_Ioi 0
  exact R.ofReal
lemma bfTest_mode (k q:ℝ):bfHistoryMode 0 q (bfTestPulse k)= -(1:ℂ)/(-2+I*(q:ℂ)):=by
  have E(u:ℝ):Complex.exp (bfRate 0 q*(u:ℂ))*bfTestPulse k u=Complex.exp ((-2+I*(q:ℂ))*(u:ℂ)):=by
    rw[bfTestPulse,Complex.ofReal_exp,←Complex.exp_add];congr 1;unfold bfRate;push_cast;ring
  unfold bfHistoryMode;rw[integral_Ici_eq_integral_Ioi];simp_rw[E]
  rw[integral_exp_mul_complex_Ioi (show (-2+I*(q:ℂ)).re<0 by simp [Complex.mul_re])];simp
lemma bfTest_mode_sq (k q:ℝ):‖bfHistoryMode 0 q (bfTestPulse k)‖^2=1/(4+q^2):=by
  rw[bfTest_mode,←Complex.normSq_eq_norm_sq,Complex.normSq_div,Complex.normSq_neg,Complex.normSq_one,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,pow_two];ring
def bfTestPower (b:ℝ):ℝ:=2*(∫k in Ioo (0:ℝ) b,plWeight k/(4+k^2))
lemma bfTest_power_pos {b:ℝ}(B:0<b):0<bfTestPower b:=by
  have G(k:ℝ)(K:k∈Ioo (0:ℝ) b):0<plWeight k/(4+k^2):=div_pos (plWeight_pos K.1) (by positivity)
  have J:IntegrableOn (fun k:ℝ=>plWeight k/(4+k^2)) (Ioo 0 b):=by
    apply bf_band_int ((plWeight_cont.measurable.div (by fun_prop)).aestronglyMeasurable) (b/(2*Real.pi))
    intro k K;rw[Pi.div_apply,Real.norm_eq_abs,abs_of_pos (G k K)];exact (div_le_self (plWeight_pos K.1).le (by nlinarith [sq_nonneg k])).trans (plWeight_bound K.1.le K.2.le)
  apply mul_pos (by norm_num) ((setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_mem (μ:=volume) measurableSet_Ioo |>.mono fun k K=>(G k K).le) J).mpr ?_)
  apply lt_of_lt_of_le (show 0<volume (Ioo (0:ℝ) b) by rw[Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_pos.mpr B) (measure_mono ?_)
  exact fun k K=>⟨(G k K).ne',K⟩
theorem calibrated_h2_ringdown (P:H2RadialPlancherel){b:ℝ}(B:0<b):
    0<bfTestPower b ∧ Tendsto (fun t:ℝ=>Real.exp (2*t)*bfH2Power b bfTestPulse t) atTop (𝓝 (bfTestPower b)):=by
  refine ⟨bfTest_power_pos B,?_⟩
  have H:=(h2_postpulse_ringdown P B (bfTest_band b)).2
  unfold bfWeightEnergy bfPositiveRay bfNegativeRay at H;simp_rw[bfTest_mode_sq] at H
  simpa [bfTestPower,two_mul,div_eq_mul_inv] using H
#print axioms calibrated_h2_ringdown
end
end AdS4CFT3.Scalar.Thermal
