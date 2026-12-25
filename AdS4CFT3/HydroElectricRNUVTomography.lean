import AdS4CFT3.HydroElectricRNAllMomentumCrossing

/-!
# Recover a charged horizon from one electric ultraviolet spectrum

No stress source, mixed detector, integral over the interior of a
frequency band, or independent thermometer is required. The leading JJ
plateau fixes T; the fifth-order tail fixes |n|. The positive charge
branch makes this inversion unique. Equality on a sufficiently high
frequency tail suffices, not equality at every real frequency.
-/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

def electricTrace (F : Spectrum) (ω : ℝ) := ω*(F electricSource electricSource ω).im

def rawTemperature (K : ℝ) (j : ℝ → ℝ) := limUnder atTop j/K^2

def fifthReading (K : ℝ) (j : ℝ → ℝ) :=
  let U:=limUnder atTop j
  limUnder atTop (fun ω:ℝ=>ω^4*(j ω-U-(K^2*U/2)/ω^2))

def unsignedDensity (K : ℝ) (j : ℝ → ℝ) :=
  Real.sqrt (4*(fifthReading K j/limUnder atTop j-3*K^4/8))

theorem raw_temperature {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    rawTemperature K (electricTrace (dimensionalAxis hot r K))=RN.horizonTemp Q r :=
  temperature_readback qp rp hot kn

theorem absorption_state_fifth {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    let T:=RN.horizonTemp Q r; let N:=RN.numberDensity Q r
    Tendsto (fun ω:ℝ=>ω^4*(electricTrace (dimensionalAxis hot r K) ω-T*K^2-(K^2*(T*K^2)/2)/ω^2))
      atTop (𝓝 ((3*K^4/8+N^2/4)*(T*K^2))) := by
  have lg:Tendsto (fun ω:ℝ=>‖lap ω‖) atTop atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  have E:=physical_expansion qp rp hot kn electricSource electricSource realAxis lg
  simp_rw [physical_axis qp rp hot kn electricSource electricSource] at E
  simp only [lap,Transfer.edge_inversion] at E
  change Tendsto (fun ω:ℝ=>(dimensionalAxis hot r K electricSource electricSource ω-
    Transfer.matrixJet _ _ (K^2) _ (Transfer.edge ω⁻¹))/(Transfer.edge ω⁻¹)^5) atTop (𝓝 0) at E
  have h:=Transfer.absorbed_limit E
  simpa only [electricTrace,physicalContinuum,electricSource,mul_zero,mul_one,zero_add] using h

theorem uv_density_exact {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    unsignedDensity K (electricTrace (dimensionalAxis hot r K))=RN.numberDensity Q r := by
  let T:=RN.horizonTemp Q r; let n:=RN.numberDensity Q r
  let j:=electricTrace (dimensionalAxis hot r K)
  have h:limUnder atTop j=T*K^2 := by
    change plateau (dimensionalAxis hot r K) electricSource electricSource=_
    rw [plateau_eq qp rp]; simp [T,physicalContinuum,electricSource]
  have z:fifthReading K j=(3*K^4/8+n^2/4)*(T*K^2) := by
    unfold fifthReading; rw [h]; exact (absorption_state_fifth qp rp hot kn).limUnder_eq
  have U:T*K^2≠0 := mul_ne_zero (temperature_positive rp hot).ne' (pow_ne_zero 2 kn)
  change Real.sqrt (4*(fifthReading K j/limUnder atTop j-3*K^4/8))=n
  rw [z,h,mul_div_cancel_right₀ _ U,show 4*(3*K^4/8+n^2/4-3*K^4/8)=n^2 by ring]
  exact Real.sqrt_sq (by unfold n RN.numberDensity; positivity)

theorem quotient_data_agree {j l : ℝ → ℝ} (eq : j=ᶠ[atTop] l) (K : ℝ) :
    rawTemperature K j=rawTemperature K l ∧ unsignedDensity K j=unsignedDensity K l := by
  have L:limUnder atTop j=limUnder atTop l := by unfold Filter.limUnder; rw [Filter.map_congr eq]
  have h:fifthReading K j=fifthReading K l := by
    let U:=limUnder atTop l
    let y:=fun (s:ℝ→ℝ) (ω:ℝ)=>ω^4*(s ω-U-(K^2*U/2)/ω^2)
    have E:y j=ᶠ[atTop] y l := by filter_upwards [eq] with ω hx; unfold y;rw [hx]
    unfold fifthReading;rw [L];exact congrArg Filter.lim (Filter.map_congr E)
  simp [rawTemperature,unsignedDensity,L,h]

/-- Restoring r and Q from *only the eventual electric tail*. The
proof does not replace equality of the full mixed-source data by a guess. -/
theorem electric_tail_injective {Q r P R K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (pp : 0<P) (Rp : 0<R) (Hot : P^2<3) (kn : K≠0)
    (e : electricTrace (dimensionalAxis hot r K)=ᶠ[atTop] electricTrace (dimensionalAxis Hot R K)) : Q=P ∧ r=R := by
  obtain ⟨T,N⟩:=quotient_data_agree e K
  rw [raw_temperature qp rp hot kn,raw_temperature pp Rp Hot kn] at T
  rw [uv_density_exact qp rp hot kn,uv_density_exact pp Rp Hot kn] at N
  apply spectral_injective qp rp hot pp Rp Hot kn
  · simpa only [temperature_readback qp rp hot kn,temperature_readback pp Rp Hot kn] using T
  · simpa only [(one_point_readback qp rp hot kn).2,(one_point_readback pp Rp Hot kn).2] using N

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
