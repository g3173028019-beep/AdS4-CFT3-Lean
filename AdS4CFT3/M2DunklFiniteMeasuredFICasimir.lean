import AdS4CFT3.M2DunklFinitePhysicalFIPeriod
import AdS4CFT3.M2FICasimir
/-! # Matching the nonlinear Cherednik contact to the measured color Casimir
One side is an actual operator commutator of Weyl-averaged protected
moments. The other is the independent matrix-oscillator insertion in
the normalized, FI-twisted Fermi-gas sphere integral. The equality
concerns this specified observable, not arbitrary spherical traces.
The older integral is written in the archive's half-radius convention. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
open MeasureTheory M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral
variable {N:ℕ}

def sphereColorCasimir (ζ:ℝ)(n:ℕ):ℂ:=
  (∫x:Cfg n,MassGas.twist (-ζ) x*((QuantumGas.minor 1 x*
    M2MatrixWard.vacuum ((M2AllRankColor.mu (M2MatrixWard.coord x)^2).trace):ℝ):ℂ))/
    ((n.factorial:ℂ)*MassGas.partition 1 n (2*ζ))

theorem color_constraint_is_twice_period (ζ:ℝ):M2FICasimir.lam ζ=2*fiPeriod ζ:=by
  unfold M2FICasimir.lam fiPeriod;ring

theorem sphere_color_quadratic (ζ:ℝ)(n:ℕ):
    sphereColorCasimir ζ n= -(n:ℂ)*((n:ℂ)-1)*(1+4*(ζ:ℂ)^2):=
  (M2FICasimir.physical_tower ζ n 2).trans (M2FICasimir.quadratic ζ n)

/-- Operator scalar measured by the actual normalized matrix integral. -/
theorem physical_sphere_anomaly_bridge (ζ:ℝ)(n:ℕ):
    trueCubicAnomaly n (fiPeriod ζ)=(3/2:ℂ)*(n:ℂ)-(3/8:ℂ)*sphereColorCasimir ζ n:=by
  rw [physical_FI_scalar,sphere_color_quadratic];ring

theorem nonlinear_operator_sphere_readout (ζ:ℝ)(P:Wave N)(sym:P.IsSymmetric):
    bracket (traceMomentum N (fiPeriod ζ) 3) (tracePosition N 3) P=
      (9:ℂ) • mixedTwoTwo N (fiPeriod ζ) P+
      ((3/2:ℂ)*(N:ℂ)-(3/8:ℂ)*sphereColorCasimir ζ N) • P:=by
  rw [←physical_sphere_anomaly_bridge]
  have h:=actual_nonlinear_cubic_ward (fiPeriod ζ) P sym
  calc
    _=(9:ℂ) • mixedTwoTwo N (fiPeriod ζ) P+
        (bracket (traceMomentum N (fiPeriod ζ) 3) (tracePosition N 3) P-
          (9:ℂ) • mixedTwoTwo N (fiPeriod ζ) P):=by abel
    _=_:=by rw [h]

#print axioms physical_sphere_anomaly_bridge
#print axioms nonlinear_operator_sphere_readout
end AdS4CFT3.M2DunklFinite
