import AdS4CFT3.ThermalQuotientCanonicalSign

/-! A regular BF ratio h=φ/f has a continuous scaled derivative p=2uR²h′.
This includes the actual canonical cubic family. It controls the energy
and the Einstein constraint all the way to the conformal boundary. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

structure QSourceRatio (h p:ℝ→ℝ):Prop where
  hcont:ContinuousOn h (Icc 0 1)
  pcont:ContinuousOn p (Icc 0 1)
  jet:∀u∈Ioc (0:ℝ) 1,HasDerivAt h (p u/(2*u*qRed u^2)) u
def qSlopeExt (u:ℝ):ℝ:=if u=0 then 3/4 else qLogSlope u
lemma qSlopeExt_cont:ContinuousOn qSlopeExt (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u;have C:ContinuousWithinAt qSlopeExt (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qSlopeExt 0=3/4 by simp[qSlopeExt] ];apply qSlope_limit.congr';filter_upwards[self_mem_nhdsWithin] with x X;simp[qSlopeExt,(show 0<x from X).ne']
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono Icc_subset_Ici_self
  · apply ContinuousAt.continuousWithinAt;apply (qSlope_cont_pos P).congr_of_eventuallyEq;filter_upwards[Ioi_mem_nhds P] with x X;simp[qSlopeExt,(show 0<x from X).ne']
lemma qSlopeExt_pos {u:ℝ}(U:u∈Icc (0:ℝ) 1):0<qSlopeExt u:=by rcases U.1.eq_or_lt with E|P;subst u;norm_num[qSlopeExt];rw[qSlopeExt,if_neg P.ne'];exact lt_of_lt_of_le (by norm_num) (qLogSlope_bounds P).1
def qDerivativeRatio (h p:ℝ→ℝ)(u:ℝ):ℝ:=h u+p u*qRedInv u^2/(2*qSlopeExt u)
lemma qDerivativeRatio_cont {h p:ℝ→ℝ}(H:QSourceRatio h p):ContinuousOn (qDerivativeRatio h p) (Icc 0 1):=H.hcont.add ((H.pcont.mul (qRedInv_cont.pow 2)).div (continuousOn_const.mul qSlopeExt_cont) (fun u U=>(mul_pos (by norm_num) (qSlopeExt_pos U)).ne'))
def qFromRatio (h:ℝ→ℝ)(u:ℝ):ℝ:=qStatic u*h u
lemma qFromRatio_jet {h p:ℝ→ℝ}(H:QSourceRatio h p){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qFromRatio h) (deriv qStatic u*qDerivativeRatio h p u) u:=by
  apply ((qStatic_diff U.1).hasDerivAt.fun_mul (H.jet u U)).congr_deriv
  have F:0<qStatic u:=qStatic_pos U.1;have D:0<deriv qStatic u:=qStatic_dpos U.1;have R:=qRed_positive U.1
  rw[qDerivativeRatio,qRedInv,if_neg U.1.ne',qSlopeExt,if_neg U.1.ne',qLogSlope];field_simp[F.ne',D.ne',R.ne',U.1.ne'] <;> ring
lemma qFromRatio_seed {h p:ℝ→ℝ}(H:QSourceRatio h p):QGravitySeed (qFromRatio h):=by
  have R:=qDerivativeRatio_cont H
  have V:ContinuousOn (deriv (qFromRatio h)) (Ioc 0 1):=(qSeed_static.regular.mul (R.mono Ioc_subset_Icc_self)).congr fun u U=>(qFromRatio_jet H U).deriv
  refine ⟨qStatic_cont.mul H.hcont,V,?_⟩
  have J:=qNorm_integrable.mul_continuousOn (show ContinuousOn (fun u=>qDerivativeRatio h p u^2) (uIcc 0 1) by rw[uIcc_of_le zero_le_one];exact R.pow 2)
  apply J.congr_uIoo;intro u U;rw[uIoo_of_lt zero_lt_one] at U
  change qNormSlope u*(qDerivativeRatio h p u)^2=qSeedNorm (qFromRatio h) u
  rw[qNormSlope,qSeedNorm,(qFromRatio_jet H ⟨U.1,U.2.le⟩).deriv];ring
def qCanRatio (g γ a u:ℝ):ℝ:=a+a^3*(-qGreen (qEffectiveLoad g γ) u+qTemperatureCoeff γ/2*qWG qShapeMult qUnit u)
def qCanScaledD (g γ a u:ℝ):ℝ:=a^3*(-qTailAvg (qEffectiveLoad g γ) u+qTemperatureCoeff γ/2*qShapeMult u)
lemma qCanRatio_regular (g γ a:ℝ):QSourceRatio (qCanRatio g γ a) (qCanScaledD g γ a):=by
  have C:=qEffective_cont g γ;have M:=qShapeMult_cont.continuousOn (s:=Icc (0:ℝ) 1);have D:ContinuousOn qUnit (Icc 0 1):=continuousOn_const
  refine ⟨continuousOn_const.add (continuousOn_const.mul ((qGreen_cont C).neg.add (continuousOn_const.mul (qWG_cont M D)))),continuousOn_const.mul ((qTailAvg_cont C).continuousOn.neg.add (continuousOn_const.mul M)),?_⟩
  intro u U;apply ((((qGreen_jet C U).neg.add ((qWG_jet M D U).const_mul (qTemperatureCoeff γ/2))).const_mul (a^3)).const_add a).congr_deriv
  rw[qWS,qLoad,qClamp_eq (Ioc_subset_Icc_self U),qGreenSlope,qGreenSlope,qUnit_avg,qCanScaledD];ring
lemma qCanonical_as_ratio (g γ a:ℝ):qCanonicalField g γ a=qFromRatio (qCanRatio g γ a):=by funext u;unfold qCanonicalField qCanonicalThird qMix qThird qCorrection qShapeTang qFromRatio qCanRatio;ring
#print axioms qFromRatio_seed
#print axioms qCanRatio_regular
end
end AdS4CFT3.Scalar.Thermal
