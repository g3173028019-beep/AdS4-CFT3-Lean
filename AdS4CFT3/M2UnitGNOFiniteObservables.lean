import AdS4CFT3.M2TopologicalFIRemoveRegulator
/-! # Physical normalized finite-rank sphere response in the Hopf direction
The normalization follows from the original (equal average) angular FI
coupling, not an arbitrary choice of two trial mass coordinates. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter
def sphereUnitTopFree (k n:ℕ)(ξ:ℝ):ℝ:=
  -log (spectralTwoMass k n ((2/(k:ℝ))*ξ) ((2/(k:ℝ))*ξ)).re

def singleMassFree (k n:ℕ)(m:ℝ):ℝ:= -log (partition k n m).re

/-- Common convention for the supersymmetric S³ flavor Ward coefficient.
The current of one minimal GNO unit has no remaining arbitrary rescaling. -/
def localizedTauTop (k n:ℕ):ℝ:=2/π^2*deriv (deriv (sphereUnitTopFree k n)) 0

theorem sphere_dictionary_of_original {k:ℕ}(hk:0<k)(n:ℕ)(ξ:ℝ):
    Tendsto (originalTopologicalAbel k n ξ) (𝓝[>] 0)
      (𝓝 (spectralTwoMass k n ((2/(k:ℝ))*ξ) ((2/(k:ℝ))*ξ))) :=by
  simpa only [div_mul_eq_mul_div] using original_unit_GNO_mass_path hk n ξ

end AdS4CFT3.MassGas.TwoSource
