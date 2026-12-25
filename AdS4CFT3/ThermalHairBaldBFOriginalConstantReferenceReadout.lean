import AdS4CFT3.ThermalQuotientLogScheme
import AdS4CFT3.ThermalHairBaldBFConstantModeThresholdMatching

/-! # Original qRed marginal profile is the verified physical reference

Bind the literal original homogeneous quotient qRed, reduced
flux qRedFluxError, reduced Gauss jet, logarithmic finite
part and refined BF flux to the new physical unit-radius
constant-harmonic comparison. The deep old quotient source
closure is recorded separately; the independent new Weyl
transport and coefficient matching proofs do not replace
these original data by invented profile assumptions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

def originalConstantUnitBFReference:
    UnitConstantBFReference qRed qRedFluxError:=
  ⟨fun u U=>qRed_positive U,fun u U=>qRed_diff U,fun u _=>rfl,
    fun u U=>qRedFluxError_jet U,qRed_trace,qFlux_error_refined⟩

theorem original_constant_series_finite_ratio:
    finiteCoefficient 1 (3/16)/(2*logCoefficient 1 (3/16))=3*Real.log 2:=
  actual_constant_series_finite_ratio_matches_reference originalConstantUnitBFReference

theorem original_positive_harmonic_physical_BF_strict_gap {lam z μ:ℝ}
    (lp:0<lam) (zp:0≤z) (mp:0<μ):
    β lam z μ/α lam z<3*Real.log 2+Real.log μ:=
  actual_positive_harmonic_physical_BF_below_constant_threshold originalConstantUnitBFReference lp zp mp

#print axioms original_constant_series_finite_ratio
#print axioms original_positive_harmonic_physical_BF_strict_gap
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
