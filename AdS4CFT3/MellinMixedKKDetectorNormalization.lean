import AdS4CFT3.MellinMixedKKIntegratedPhaseWeight
/-!
# Normalization independent of a finite-shell estimate

Certify the unit total of the *specified physical logarithmic density*,
with its real endpoint conventions. The angular primitive is differentiated
only in the open interval; its endpoint continuity follows separately
from x log x→0. Therefore the later normalization of the finite estimator
is not a circular assignment of unit integral to the target.
-/
namespace AdS4CFT3.MellinMixedKKDetectorNormalization
open Real Set Filter MeasureTheory
open scoped Interval Topology
open MellinMixedKKAllEdgeOrders (y q)
open MellinMixedKKPhysicalChargeDensity
open MellinMixedKKIntegratedPhaseWeight
noncomputable section

theorem physical_continuous : Continuous physical := by
  have A:Continuous (fun x:ℝ=>log (1+y x)) :=
    (continuous_const.add y_cont).log (fun x=>by change 1+y x≠0;unfold y;positivity)
  have B:=(((continuous_id.pow 6).mul A).sub ((continuous_id.pow 5).mul continuous_mul_log)).const_mul K
  apply B.congr;intro x
  change K*(x^6*log (1+y x)-x^5*(x*log x))=_
  unfold physical;ring

def primitive (t:ℝ):ℝ:=cos t*physical (cos t)

theorem primitive_cont:Continuous primitive:=continuous_cos.mul (physical_continuous.comp continuous_cos)

theorem primitive_on_angle {t:ℝ} (ht:t∈Set.Icc 0 (π/2)) :
    primitive t = K*(cos t^7*(log (1+sin t)-log (cos t))) := by
  unfold primitive physical
  rw [onAngle ht];ring

theorem primitive_derivative {t:ℝ} (ht:t∈Set.Ioo 0 (π/2)) :
    HasDerivAt primitive (K*cos t^6-7*(physical (cos t)*sin t)) t := by
  have st:0≤sin t:=sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2,pi_pos])
  have sp:0<1+sin t:=by linarith
  have cp:0<cos t:=cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have sq:cos t*(cos t/(1+sin t)-(-sin t)/cos t)=1:=by
    field_simp [sp.ne',cp.ne'];nlinarith [sin_sq_add_cos_sq t]
  have W:=(((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_sin t)).log sp.ne').sub ((hasDerivAt_cos t).log cp.ne')
  have D:=(((hasDerivAt_cos t).pow 7).mul W).const_mul K
  have E:HasDerivAt (fun t=>K*(cos t^7*(log (1+sin t)-log (cos t))))
      (K*cos t^6-7*(physical (cos t)*sin t)) t := by
    convert D using 1
    unfold physical
    rw [onAngle ⟨ht.1.le,ht.2.le⟩]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    norm_num1
    linear_combination -K*cos t^6*sq
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact primitive_on_angle ⟨hs.1.le,hs.2.le⟩

theorem normalized_mass : (∫x in (0:ℝ)..1,physical x)=1 := by
  have H:0≤π/2:=by positivity
  have CI:IntervalIntegrable (fun t=>cos t^6) volume 0 (π/2):=(continuous_cos.pow 6).intervalIntegrable ..
  have SI:IntervalIntegrable (fun t=>physical (cos t)*sin t) volume 0 (π/2):=
    ((physical_continuous.comp continuous_cos).mul continuous_sin).intervalIntegrable ..
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le H primitive_cont.continuousOn
    (fun t ht=>primitive_derivative ht) ((CI.const_mul K).sub (SI.const_mul 7))
  rw [intervalIntegral.integral_sub (CI.const_mul K) (SI.const_mul 7),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at E
  rw [←substitution physical physical_continuous] at E
  have z:primitive (π/2)=0:=by simp [primitive]
  have o:primitive 0=0:=by norm_num [primitive,physical,y,q]
  rw [z,o,sub_zero] at E
  change K*cosMoment 6-7*(∫x in (0:ℝ)..1,physical x)=0 at E
  rw [cos_values.1] at E
  have A:K*(5*π/32)=7:=by unfold K;field_simp [pi_ne_zero];ring
  rw [A] at E;linarith

theorem
    optical_deficiency : (∫x in (0:ℝ)..1,physical x)-
      (∫x in (0:ℝ)..1,predicted MellinMixedKKInwardJets.jet 3 x)=opticalResidual := by
  rw [normalized_mass,jet_residual]

#print axioms normalized_mass
end
end AdS4CFT3.MellinMixedKKDetectorNormalization
