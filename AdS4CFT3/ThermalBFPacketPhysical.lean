import AdS4CFT3.ThermalBFPacketRingdown

/-! The radial H² finite-norm ringdown observable in position space. The
only transform input is the standard finite-band H² Plancherel isometry
already used for the unstable mixed-boundary packet. This independent
standard-quantization BF observable decays rather than grows. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma bf_band_to_spectral {F:ℝ→ℝ→ℂ}{b C:ℝ}(H:BFHistoryBand F b C):
    BFSpectralHistory (Ioo 0 b) plWeight F:=by
  refine ⟨H.joint,H.fibre,bf_band_int (plWeight_cont.measurable.mul ((bfMass_meas H.joint).pow_const 2)).aestronglyMeasurable (b/(2*Real.pi)*C^2) ?_⟩
  intro k K;change ‖plWeight k*bfHistoryMass (F k)^2‖≤_;rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (plWeight_pos K.1).le (sq_nonneg _))]
  exact mul_le_mul (plWeight_bound K.1.le K.2.le) (pow_le_pow_left₀ (bfMass_nonneg _) (H.bound k K) 2) (sq_nonneg _) (div_nonneg (K.1.trans K.2).le (by positivity))
def bfH2Wake (b:ℝ)(F:ℝ→ℝ→ℂ)(t r:ℝ):ℂ:=hSynthesis b (bfPostSpectrum F t) r
def bfH2Power (b:ℝ)(F:ℝ→ℝ→ℂ)(t:ℝ):ℝ:=∫r in Ioi (0:ℝ),polarArea r*‖bfH2Wake b F t r‖^2
lemma bfH2_parseval (P:H2RadialPlancherel){F:ℝ→ℝ→ℂ}{b C:ℝ}(B:0<b)(H:BFHistoryBand F b C){t:ℝ}(T:0<t):
    IntegrableOn (fun r=>polarArea r*‖bfH2Wake b F t r‖^2) (Ioi 0) ∧ bfH2Power b F t=bfWeightEnergy (Ioo 0 b) plWeight (bfPostSpectrum F t):=by
  apply P.finiteBand b B (bfPostSpectrum F t) (bfAfter_meas H.joint t);refine ⟨1/Real.sinh t*C,?_⟩
  intro k K;exact (bfAfter_norm (H.fibre k K) k T).trans (mul_le_mul_of_nonneg_left (H.bound k K) (by positivity [Real.sinh_pos_iff.mpr T]))
/-- Quasinormal doubling survives in the k=0 generalized mode, but not
coherently in the integrated norm of a genuine finite-band H² packet. -/
theorem h2_postpulse_ringdown (P:H2RadialPlancherel){F:ℝ→ℝ→ℂ}{b C:ℝ}(B:0<b)(H:BFHistoryBand F b C):
    (∀t:ℝ,0<t→IntegrableOn (fun r=>polarArea r*‖bfH2Wake b F t r‖^2) (Ioi 0)) ∧
    Tendsto (fun t:ℝ=>Real.exp (2*t)*bfH2Power b F t) atTop (𝓝 (bfWeightEnergy (Ioo 0 b) plWeight (bfPositiveRay F)+bfWeightEnergy (Ioo 0 b) plWeight (bfNegativeRay F))):=by
  refine ⟨fun _ T=>(bfH2_parseval P B H T).1,?_⟩
  apply (postpulse_energy_dephasing measurableSet_Ioo plWeight_cont.measurable (fun _ K=>(plWeight_pos K.1).le) (bf_band_to_spectral H)).congr'
  filter_upwards[eventually_gt_atTop (0:ℝ)] with t T;rw[(bfH2_parseval P B H T).2]
#print axioms h2_postpulse_ringdown
end
end AdS4CFT3.Scalar.Thermal
