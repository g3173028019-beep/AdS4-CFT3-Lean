import AdS4CFT3.HydroElectricRNPressureReadout
import AdS4CFT3.HydroElectricRNUVTomography

/-!
# A three-reading equation-of-state check using only the electric channel

A single fixed nonzero momentum provides three separately defined
quantities: the absorptive plateau, its matter-sensitive correction,
and the leading dispersive tail. They read T, n and P in a positive
charged state. These three quantities cannot be independently specified
on the two-parameter RN family. The identities below are operational
checks on the UV data, not fits to independently supplied thermodynamics.
-/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open ElectricJet Mixed Grand

def phaseAmplitude (S : Spectrum) := limUnder atTop (fun ω:ℝ=> -ω^6*(S electricSource electricSource ω).re)

def phasePressure (K : ℝ) (S : Spectrum) := 8*phaseAmplitude S/(3*rawTemperature K (electricTrace S)*K^4)

theorem phase_pressure_readback {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    phasePressure K (dimensionalAxis hot r K)=RN.pressure Q r := by
  have e:= (pure_current_pressure qp rp hot kn).limUnder_eq
  unfold phasePressure phaseAmplitude
  rw [e,raw_temperature qp rp hot kn]
  have tn:RN.horizonTemp Q r≠0 := (temperature_positive rp hot).ne'
  field_simp [tn,kn] <;> ring

/-- The density enters as an absolute value in a current-current
quadrature; the positive-Q restriction selects its sign. -/
theorem electric_uv_triple {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    let S:=dimensionalAxis hot r K
    rawTemperature K (electricTrace S)=RN.horizonTemp Q r ∧
    unsignedDensity K (electricTrace S)=RN.numberDensity Q r ∧ phasePressure K S=RN.pressure Q r :=
  ⟨raw_temperature qp rp hot kn,uv_density_exact qp rp hot kn,phase_pressure_readback qp rp hot kn⟩

theorem electric_uv_eos {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    let S:=dimensionalAxis hot r K; let T:=rawTemperature K (electricTrace S)
    let n:=unsignedDensity K (electricTrace S); let P:=phasePressure K S
    P=4*r^3-4*Real.pi*T*r^2 ∧ n^2=4*r*(P-r^3) := by
  obtain ⟨u,v,w⟩:=electric_uv_triple qp rp hot kn; dsimp only;rw [u,v,w]
  unfold RN.pressure RN.horizonTemp RN.numberDensity; constructor
  · field_simp [Real.pi_ne_zero] <;> ring
  · ring

/-- Eventual data suffice: identical asymptotic *complex* electric
traces must have the same pressure, not just the same absorption sum. -/
theorem phase_invariant {S S' : Spectrum} (K : ℝ)
    (h : S electricSource electricSource=ᶠ[atTop] S' electricSource electricSource) :
    phasePressure K S=phasePressure K S' := by
  have a:electricTrace S=ᶠ[atTop] electricTrace S' := by filter_upwards [h] with x e; unfold electricTrace;rw [e]
  have e:phaseAmplitude S=phaseAmplitude S' := by
    apply congrArg Filter.lim (Filter.map_congr (f:=atTop) ?_)
    filter_upwards [h] with x e; change -(x^6)*(S electricSource electricSource x).re= -x^6*(S' electricSource electricSource x).re; rw [e]
  unfold phasePressure; rw [e,(quotient_data_agree a K).1]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
