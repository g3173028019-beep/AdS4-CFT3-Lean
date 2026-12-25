import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalResidue
/-!
# Literal temporal metric/gauge source density residues
The ordinary unit h_tt source gives invariant h=−K; the
ordinary unit a_t source gives invariant z=K. Both local
density contacts are exactly zero in this temporal pair.
Thus the actual Laurent coefficients in the ordinary source
normalization are obtained by multiplying columns by −K,K.
This distinguishes physical source scaling from invariant
hydrodynamic residue divergences.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def temporalMetricSource:MetricSources:=⟨1,0,0,0⟩
def noMetricSource:MetricSources:=⟨0,0,0,0⟩
def temporalElectricSource:ElectricSources:=⟨1,0⟩
def noElectricSource:ElectricSources:=⟨0,0⟩

def temporalColumns (K:ℂ) (R:Readout):Readout:=
  ⟨-K*R.energyMetric,K*R.energyElectric,-K*R.densityMetric,K*R.densityElectric⟩

def continuedTemporalDensity (F:PhysicalFamily) (s:ℂ):Readout:=
  ⟨(continuedNormalCurve F temporalMetricSource noElectricSource s).tt,
    (continuedNormalCurve F noMetricSource temporalElectricSource s).tt,
    (continuedNormalCurve F temporalMetricSource noElectricSource s).a_t,
    (continuedNormalCurve F noMetricSource temporalElectricSource s).a_t⟩

lemma temporal_invariant_sources (F:PhysicalFamily) (s:ℂ):
    F.h temporalMetricSource s= -(F.K:ℂ)∧F.z noElectricSource s=0∧
    F.h noMetricSource s=0∧F.z temporalElectricSource s=(F.K:ℂ):=by
  unfold PhysicalFamily.h PhysicalFamily.z invMetric invElectric
  simp [temporalMetricSource,temporalElectricSource,noElectricSource,noMetricSource,F.K_eq]
  ring

lemma temporal_source_contacts_zero (F:PhysicalFamily) (s:ℂ):
    energyContact F.a temporalMetricSource=0∧
    chargeContact F.a F.K F.μ temporalMetricSource (F.h temporalMetricSource s)=0∧
    energyContact F.a noMetricSource=0∧
    chargeContact F.a F.K F.μ noMetricSource (F.h noMetricSource s)=0:=by
  obtain ⟨H,_,Z,_⟩:=temporal_invariant_sources F s
  rw [H,Z]
  simp [energyContact,chargeContact,temporalMetricSource,noMetricSource]
  field_simp [ofReal_ne_zero.mpr F.Kpos.ne',ofReal_ne_zero.mpr F.μpos.ne']
  ring

theorem actual_continued_temporal_columns (F:PhysicalFamily) (s:ℂ):
    continuedTemporalDensity F s=
      temporalColumns (F.K:ℂ) (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot s):=by
  obtain ⟨H,Z,H0,Z0⟩:=temporal_invariant_sources F s
  obtain ⟨CE,CJ,DE,DJ⟩:=temporal_source_contacts_zero F s
  let R:=continuedDensityCurve F.a F.K F.μ F.apos.le F.hot s
  have E1:(continuedNormalCurve F temporalMetricSource noElectricSource s).tt= -(F.K:ℂ)*R.energyMetric:=by
    change fullEnergy F.a R temporalMetricSource (F.h temporalMetricSource s) (F.z noElectricSource s)=_
    unfold fullEnergy Readout.energy
    rw [H,Z,CE]
    ring
  have E2:(continuedNormalCurve F noMetricSource temporalElectricSource s).tt=(F.K:ℂ)*R.energyElectric:=by
    change fullEnergy F.a R noMetricSource (F.h noMetricSource s) (F.z temporalElectricSource s)=_
    unfold fullEnergy Readout.energy
    rw [H0,Z0,DE]
    ring
  have J1:(continuedNormalCurve F temporalMetricSource noElectricSource s).a_t= -(F.K:ℂ)*R.densityMetric:=by
    change fullCharge F.a F.K F.μ R temporalMetricSource (F.h temporalMetricSource s) (F.z noElectricSource s)=_
    unfold fullCharge Readout.charge
    rw [CJ,H,Z]
    ring
  have J2:(continuedNormalCurve F noMetricSource temporalElectricSource s).a_t=(F.K:ℂ)*R.densityElectric:=by
    change fullCharge F.a F.K F.μ R noMetricSource (F.h noMetricSource s) (F.z temporalElectricSource s)=_
    unfold fullCharge Readout.charge
    rw [DJ,H0,Z0]
    ring
  unfold continuedTemporalDensity temporalColumns
  change (⟨_,_,_,_⟩:Readout)=⟨-(F.K:ℂ)*R.energyMetric,(F.K:ℂ)*R.energyElectric,
    -(F.K:ℂ)*R.densityMetric,(F.K:ℂ)*R.densityElectric⟩
  rw [E1,E2,J1,J2]

theorem actual_temporal_density_residue {F:PhysicalFamily} {s:ℂ} {Q:Readout}
    (R:DensityResidueAt (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot) s Q):
    DensityResidueAt (continuedTemporalDensity F) s (temporalColumns (F.K:ℂ) Q):=by
  have E:continuedTemporalDensity F=fun z=>temporalColumns (F.K:ℂ)
      (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot z):=funext (actual_continued_temporal_columns F)
  rw [E]
  constructor
  · apply (R.energyMetric.const_mul (-(F.K:ℂ))).congr
    intro z;unfold temporalColumns;ring
  · apply (R.energyElectric.const_mul (F.K:ℂ)).congr
    intro z;unfold temporalColumns;ring
  · apply (R.densityMetric.const_mul (-(F.K:ℂ))).congr
    intro z;unfold temporalColumns;ring
  · apply (R.densityElectric.const_mul (F.K:ℂ)).congr
    intro z;unfold temporalColumns;ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
