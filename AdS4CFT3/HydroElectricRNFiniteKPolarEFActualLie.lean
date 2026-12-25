import AdS4CFT3.HydroElectricRNFiniteKPolarEFGaugeLie
/-!
# Actual Lie-gauge vector field of a physical Fourier mode

All four vector components have actual radial derivatives, the
Maxwell gauge scalar has its actual derivative, and the background
metric has the exact radial derivative entering the Lie formula.
The two Fourier partial derivatives arise from true exponential
functions of the real time and longitudinal position. Thus the
finite-dimensional coordinate Lie formulas are supported by
ordinary differentiation of genuine fields.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

theorem physical_gauge_vector_D {a:ℝ} {A:Profile} {u:ℝ}
    (ha:0≤a) (hot:a<3) (U:u∈Ico 0 1) (F:A.f u=(f a u:ℂ))
    (J:ActualJet A u) (k:ℂ) (i:Fin 4):
    HasDerivAt (fun x=>inversePhase a (A.waveS k) x*gaugeVector (A.b x) (A.p x) k i)
      (inversePhase a (A.waveS k) u*gaugeVectorRadialD (A.b u) (A.p u) k i) u:=by
  fin_cases i
  · simpa [gaugeVector,gaugeVectorRadialD,timeGauge] using actual_EF_gauge_time ha hot U F J k
  · simpa [gaugeVector,gaugeVectorRadialD,radialGauge] using actual_EF_gauge_radial ha hot U F J k
  · simpa [gaugeVector,gaugeVectorRadialD,longGauge] using actual_EF_gauge_long ha hot U F J k
  · simpa [gaugeVector,gaugeVectorRadialD] using (hasDerivAt_const u (0:ℂ))

theorem physical_gauge_scalar_D {a:ℝ} {A:Profile} {u:ℝ}
    (ha:0≤a) (hot:a<3) (U:u∈Ico 0 1) (F:A.f u=(f a u:ℂ))
    (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase a (A.waveS k) x*maxwellGaugeScalar (A.b x) (A.p x) k)
      (inversePhase a (A.waveS k) u*maxwellGaugeScalarD (A.b u) (A.p u) k) u:=by
  let r:=inversePhase a (A.waveS k)
  have T:=actual_EF_gauge_time ha hot U F J k
  have L:= (inversePhaseD (s:=A.waveS k) ha hot U).mul J.ld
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

def EFBackgroundMetric (A:Profile) (u:ℝ) (i j:Fin 4):ℂ:=
  barEF (A.b u) i j/(u:ℂ)^2

lemma actual_barEF_radialD {A:Profile} {u:ℝ} (J:ActualJet A u) (i j:Fin 4):
    HasDerivAt (fun x=>barEF (A.b x) i j) (barEFD (A.b u) i j) u:=by
  fin_cases i <;> fin_cases j <;>
    simp [barEF,barEFD,Profile.b] <;> first | exact J.fd.neg | exact hasDerivAt_const _ _

/-- This is the true derivative of the unrescaled background component
u^{-2} bar{g}_{ij}. Its numerator is precisely the radial term
in the conformally scaled Lie derivative. -/
theorem actual_EF_backgroundD {A:Profile} {u:ℝ} (J:ActualJet A u) (i j:Fin 4):
    HasDerivAt (fun x=>EFBackgroundMetric A x i j)
      ((barEFD (A.b u) i j-2/(u:ℂ)*barEF (A.b u) i j)/(u:ℂ)^2) u:=by
  have n:(u:ℂ)≠0:=J.regular.x
  apply ((actual_barEF_radialD J i j).fun_div ((clockD u).fun_pow 2) (pow_ne_zero 2 n)).congr_deriv
  field_simp [n]
  ring

def fourierEnvelope (s k:ℂ) (t x:ℝ):ℂ:=Complex.exp (s*(t:ℂ)+k*(x:ℂ))

lemma fourierEnvelope_timeD (s k:ℂ) (t x:ℝ):
    HasDerivAt (fun v:ℝ=>fourierEnvelope s k v x) (s*fourierEnvelope s k t x) t:=by
  apply ((((clockD t).const_mul s).add_const (k*(x:ℂ))).cexp).congr_deriv
  unfold fourierEnvelope
  ring

lemma fourierEnvelope_spaceD (s k:ℂ) (t x:ℝ):
    HasDerivAt (fourierEnvelope s k t) (k*fourierEnvelope s k t x) x:=by
  apply ((((clockD x).const_mul k).const_add (s*(t:ℂ))).cexp).congr_deriv
  unfold fourierEnvelope
  ring

/-- A Fourier vector component with the true radial profile
has the exact independent time and space partial derivatives
used in the physical Fourier Lie derivative. -/
theorem actual_vector_fourier_derivatives (A:Profile) (a:ℝ) (k:ℂ)
    (u t x:ℝ) (i:Fin 4):
    HasDerivAt (fun v:ℝ=>fourierEnvelope (A.waveS k) k v x*
        (inversePhase a (A.waveS k) u*gaugeVector (A.b u) (A.p u) k i))
      (fourierEnvelope (A.waveS k) k t x*
        (inversePhase a (A.waveS k) u*fourierPartial (A.b u) (A.p u) k 0 i)) t ∧
    HasDerivAt (fun z:ℝ=>fourierEnvelope (A.waveS k) k t z*
        (inversePhase a (A.waveS k) u*gaugeVector (A.b u) (A.p u) k i))
      (fourierEnvelope (A.waveS k) k t x*
        (inversePhase a (A.waveS k) u*fourierPartial (A.b u) (A.p u) k 2 i)) x:=by
  constructor
  · apply ((fourierEnvelope_timeD (A.waveS k) k t x).mul_const _).congr_deriv
    simp [fourierPartial,Profile.b,efFrequency,Profile.waveS]
    ring
  · apply ((fourierEnvelope_spaceD (A.waveS k) k t x).mul_const _).congr_deriv
    simp [fourierPartial]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
