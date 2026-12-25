import AdS4CFT3.HydroNonlinearRNPhysicalMoments

/-!
# Thermodynamic tomography from a single nonzero boundary momentum

A detector has access only to the response entries as functions of
real *physical* frequency. Its own UV limit fixes the subtraction;
neither horizon radius, temperature, pressure nor charge density is
inserted into the extraction rule. Two recovered entries already
separate physical subextremal RN states; pressure is a consistency test.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

abbrev Spectrum := Source → Source → ℝ → ℂ

def plateau (F : Spectrum) (u v : Source) : ℝ :=
  limUnder atTop (fun ω:ℝ=>ω*(F u v ω).im)

def sumReading (F : Spectrum) (u v : Source) : ℝ :=
  (∫ω:ℝ,ω*(F u v ω).im-plateau F u v)/Real.pi

def temperatureReading (K : ℝ) (F : Spectrum) := plateau F electricSource electricSource/K^2
def pressureReading (K : ℝ) (F : Spectrum) :=
  sumReading F metric metric/(3*temperatureReading K F*K^2)
def densityReading (K : ℝ) (F : Spectrum) :=
  sumReading F metric electricSource/(temperatureReading K F*K^2)

theorem plateau_eq {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (K : ℝ) (u v : Source) :
    plateau (dimensionalAxis hot r K) u v=physicalContinuum (RN.horizonTemp Q r) K u v :=
  (dimensional_uv qp rp hot K u v).limUnder_eq

theorem sumReading_eq {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) (u v : Source) :
    sumReading (dimensionalAxis hot r K) u v=
      physicalSubleading (RN.horizonTemp Q r) (RN.pressure Q r) (RN.numberDensity Q r) K u v := by
  unfold sumReading; rw [plateau_eq qp rp]
  change (∫ω:ℝ,dimensionalRemainder hot r K u v ω)/Real.pi=_
  rw [(dimensional_sum qp rp hot kn u v).2,mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem temperature_readback {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    temperatureReading K (dimensionalAxis hot r K)=RN.horizonTemp Q r := by
  unfold temperatureReading; rw [plateau_eq qp rp]
  simp [physicalContinuum,electricSource,kn]

theorem one_point_readback {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    pressureReading K (dimensionalAxis hot r K)=RN.pressure Q r ∧
      densityReading K (dimensionalAxis hot r K)=RN.numberDensity Q r := by
  have T:RN.horizonTemp Q r≠0 := (Grand.temperature_positive rp hot).ne'
  unfold pressureReading densityReading; rw [temperature_readback qp rp hot kn]
  rw [sumReading_eq qp rp hot kn,sumReading_eq qp rp hot kn]
  simp [physicalSubleading,metric,electricSource]
  constructor <;> field_simp [kn,T]

/-- At fixed charge density the surface gravity is a strictly
increasing function of radius, with a quantitative lower slope bound. -/
def tempAtDensity (n r : ℝ) := (3*r-n^2/(4*r^3))/scale

theorem fixed_density_eos {r : ℝ} (rp : 0<r) (Q : ℝ) :
    tempAtDensity (RN.numberDensity Q r) r=RN.horizonTemp Q r := by
  unfold tempAtDensity RN.numberDensity RN.horizonTemp scale
  field_simp [rp.ne',Real.pi_ne_zero]; ring

theorem fixed_density_slope {r R : ℝ} (rp : 0<r) (le : r≤R) (n : ℝ) :
    3/scale*(R-r)≤tempAtDensity n R-tempAtDensity n r := by
  have RP:=rp.trans_le le
  have d:4*r^3≤4*R^3 := by gcongr
  have w:n^2/(4*R^3)≤n^2/(4*r^3) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) d
  unfold tempAtDensity; rw [show 3/scale*(R-r)=3*(R-r)/scale by ring,←sub_div,div_le_div_iff_of_pos_right scale_pos]
  linarith

theorem radius_unique {r R : ℝ} (rp : 0<r) (Rp : 0<R) (n : ℝ)
    (h : tempAtDensity n r=tempAtDensity n R) : r=R := by
  rcases lt_trichotomy r R with l|e|l
  · have w:=fixed_density_slope rp l.le n
    have pos:=mul_pos (div_pos (by norm_num : (0:ℝ)<3) scale_pos) (sub_pos.mpr l)
    linarith
  · exact e
  · have w:=fixed_density_slope Rp l.le n
    have pos:=mul_pos (div_pos (by norm_num : (0:ℝ)<3) scale_pos) (sub_pos.mpr l)
    linarith

/-- Two directly read scalars at one spatial wave number distinguish
all strictly charged positive-temperature states in this normalization. -/
theorem spectral_injective {Q r P R K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (pp : 0<P) (Rp : 0<R) (Hot : P^2<3) (kn : K≠0)
    (T : temperatureReading K (dimensionalAxis hot r K)=temperatureReading K (dimensionalAxis Hot R K))
    (N : densityReading K (dimensionalAxis hot r K)=densityReading K (dimensionalAxis Hot R K)) :
    Q=P ∧ r=R := by
  rw [temperature_readback qp rp hot kn,temperature_readback pp Rp Hot kn] at T
  rw [(one_point_readback qp rp hot kn).2,(one_point_readback pp Rp Hot kn).2] at N
  have temp:tempAtDensity (RN.numberDensity Q r) r=tempAtDensity (RN.numberDensity Q r) R := by
    rw [fixed_density_eos rp,N,fixed_density_eos Rp,T]
  have rr:=radius_unique rp Rp _ temp
  refine ⟨?_,rr⟩; subst R; unfold RN.numberDensity at N
  exact mul_right_cancel₀ (sq_pos_of_pos rp).ne' N |> (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
