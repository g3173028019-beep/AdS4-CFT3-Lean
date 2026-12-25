import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFGaugeEquivalence
import AdS4CFT3.HydroElectricRNFiniteKPolarEFActualLie
/-!
# Genuine extremal physical gauge vector and Maxwell scalar

The inverse phase has the actual radial derivative s/f at
every open exterior point. Therefore the ordinary radial
derivatives of the transformed gauge vector and gauge scalar
are the exact Einstein-Maxwell readout gauge jets, without
assuming any regularity of the singular gauge generators at
the extremal horizon.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat
lemma ext_inversePhaseD {s:ℂ} {u:ℝ} (U:u∈Ico 0 1):
    HasDerivAt (inversePhase 3 s) (inversePhase 3 s u*s/(f 3 u:ℂ)) u:=by
  have n:phase 3 s u≠0:=Complex.exp_ne_zero _
  apply ((ext_phaseD U s).inv n).congr_deriv
  unfold inversePhase
  push_cast
  field_simp [n] <;>ring

/-- The actual inverse phase reweighting adds precisely s/f
to the original radial derivative. -/
theorem ext_actual_EF_gauge_radial {A:Profile} {u:ℝ}
    (U:u∈Ico 0 1) (F:A.f u=(f 3 u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase 3 (A.waveS k) x*radialGauge A x)
      (inversePhase 3 (A.waveS k) u*shiftedRadialSlope (A.b u) (A.p u) k) u:=by
  apply ((ext_inversePhaseD U).mul J.bare_radial_gauge).congr_deriv
  rw [←F]
  change _=inversePhase 3 (A.waveS k) u*((A.Y u+(u:ℂ)*(A.d u).Y)/2+
    A.waveS k/A.f u*((u:ℂ)*A.Y u/2))
  unfold radialGauge shiftRadial
  simp only [Profile.b,Profile.p]
  ring

theorem ext_actual_EF_gauge_long {A:Profile} {u:ℝ}
    (U:u∈Ico 0 1) (F:A.f u=(f 3 u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase 3 (A.waveS k) x*longGauge A k x)
      (inversePhase 3 (A.waveS k) u*shiftedLongSlope (A.b u) (A.p u) k) u:=by
  apply ((ext_inversePhaseD U).mul (J.bare_long_gauge k)).congr_deriv
  rw [←F]
  change _=inversePhase 3 (A.waveS k) u*(-k/(A.a*A.q^2)*((A.d u).Y-(A.d u).S/2)+
    A.waveS k/A.f u*longGauge A k u)
  ring

theorem ext_actual_EF_gauge_time {A:Profile} {u:ℝ}
    (U:u∈Ico 0 1) (F:A.f u=(f 3 u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase 3 (A.waveS k) x*timeGauge A k x)
      (inversePhase 3 (A.waveS k) u*shiftedTimeSlope (A.b u) (A.p u) k) u:=by
  apply ((ext_inversePhaseD U).mul (J.bare_time_gauge k)).congr_deriv
  rw [←F]
  ring


theorem ext_physical_gauge_vector_D {A:Profile} {u:ℝ}
    (U:u∈Ico 0 1) (F:A.f u=(f 3 u:ℂ))
    (J:ActualJet A u) (k:ℂ) (i:Fin 4):
    HasDerivAt (fun x=>inversePhase 3 (A.waveS k) x*gaugeVector (A.b x) (A.p x) k i)
      (inversePhase 3 (A.waveS k) u*gaugeVectorRadialD (A.b u) (A.p u) k i) u:=by
  fin_cases i
  · simpa [gaugeVector,gaugeVectorRadialD,timeGauge] using ext_actual_EF_gauge_time U F J k
  · simpa [gaugeVector,gaugeVectorRadialD,radialGauge] using ext_actual_EF_gauge_radial U F J k
  · simpa [gaugeVector,gaugeVectorRadialD,longGauge] using ext_actual_EF_gauge_long U F J k
  · simpa [gaugeVector,gaugeVectorRadialD] using (hasDerivAt_const u (0:ℂ))

theorem ext_physical_gauge_scalar_D {A:Profile} {u:ℝ}
    (U:u∈Ico 0 1) (F:A.f u=(f 3 u:ℂ))
    (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase 3 (A.waveS k) x*maxwellGaugeScalar (A.b x) (A.p x) k)
      (inversePhase 3 (A.waveS k) u*maxwellGaugeScalarD (A.b u) (A.p u) k) u:=by
  let r:=inversePhase 3 (A.waveS k)
  have T:=ext_actual_EF_gauge_time U F J k
  have L:= (ext_inversePhaseD (s:=A.waveS k) U).mul J.ld
  have C:=((hasDerivAt_const u (1:ℂ)).sub (clockD u)).const_mul A.a
  have D:=((L.const_mul (k/(A.a*A.q^2))).sub (C.mul T))
  have E:∀x:ℝ,r x*maxwellGaugeScalar (A.b x) (A.p x) k=
      k/(A.a*A.q^2)*(r x*A.l x)-A.a*(1-(x:ℂ))*(r x*timeGauge A k x):=by
    intro x
    unfold maxwellGaugeScalar timeGauge
    simp only [Profile.b,Profile.p,Background.K]
    ring
  apply (D.congr_of_eventuallyEq (Eventually.of_forall E)).congr_deriv
  rw [←F]
  unfold maxwellGaugeScalarD Profile.waveS timeGauge Profile.d
  simp only [Profile.b,Profile.p,Background.K,efFrequency,Pi.sub_apply]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
