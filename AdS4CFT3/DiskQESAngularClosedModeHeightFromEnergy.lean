import AdS4CFT3.DiskQESAngularPositiveModeUniformEnergyHeight

/-!
# Genuine physical closed-mode height bounded by its actual energy
The closed-mode contract already ensures the total actual
radial modal energy is integrable; positivity separately
controls both weighted terms. For positive frequencies and
the true zero physical endpoint height, this gives uniform
boundedness by sqrt(E) and sharp rim decay t sqrt(t) sqrt(E)
on the same closed physical representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_closed_mode_energy_components {q : ℕ} {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v):
    IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨I,E⟩:=physical_classical_mode_density_integral G
  constructor
  · have C:ContinuousOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1):=by
      intro t T
      exact ((jacobi_radial_weight_d T).continuousAt.mul ((G.equation.jets t T).2.continuousAt.pow 2)).continuousWithinAt
    apply I.mono' (C.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have RP:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    have AP:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg RP (sq_nonneg _))]
    unfold physicalClassicalModeDensity
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (q:ℝ)) AP) (sq_nonneg (v t))]
  · have C:ContinuousOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1):=by
      intro t T
      exact ((continuousAt_const.mul (jacobi_angular_weight_d T).continuousAt).mul
        ((G.equation.jets t T).1.continuousAt.pow 2)).continuousWithinAt
    apply I.mono' (C.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have RP:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    have AP:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) AP) (sq_nonneg _))]
    unfold physicalClassicalModeDensity
    linarith only [mul_nonneg RP (sq_nonneg (deriv v t))]

theorem actual_mode_energy_nonneg {q : ℕ} {F v : ℝ→ℝ} (G : MixedPhysicalModeResponse q F v):
    0≤actualModeEnergy q v := by
  rw [←(physical_classical_mode_density_integral G).2]
  apply setIntegral_nonneg measurableSet_Ioo
  intro t T
  unfold physicalClassicalModeDensity
  exact add_nonneg (mul_nonneg (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le (sq_nonneg _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le) (sq_nonneg _))

theorem actual_closed_mode_uniform_height {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (V0 : v 0=0) (V1 : v 1=0)
    (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    |v t|≤sqrt (actualModeEnergy q v) := by
  by_cases Z:t=0
  · simp [Z,V0]
  by_cases X:t=1
  · simp [X,V1]
  have T0:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne T.1 (Ne.symm Z),lt_of_le_of_ne T.2 X⟩
  obtain ⟨R,A⟩:=actual_closed_mode_energy_components G
  have B:=actual_positive_mode_uniform_height_energy Q G.equation.jets L R A T0
  rw [(physical_classical_mode_density_integral G).2] at B
  have Q0:1≤(q:ℝ):=by exact_mod_cast Q
  have Y:(v t)^2≤(q:ℝ)*(v t)^2:=by nlinarith only [mul_le_mul_of_nonneg_right Q0 (sq_nonneg (v t))]
  have E:=actual_mode_energy_nonneg G
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_abs,sq_sqrt E]
  exact Y.trans B

theorem actual_closed_mode_rim_height {q : ℕ} {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (V0 : v 0=0)
    (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {t : ℝ} (T : 0≤t) (T1 : t≤1/2):
    |v t|≤(2/3)*sqrt (actualModeEnergy q v)*t*sqrt t := by
  by_cases Z:t=0
  · simp [Z,V0]
  have T0:0<t:=lt_of_le_of_ne T (Ne.symm Z)
  obtain ⟨R,A⟩:=actual_closed_mode_energy_components G
  have B:=actual_positive_mode_rim_height_total_energy G.equation.jets L R A T0 T1
  rw [(physical_classical_mode_density_integral G).2] at B
  have E:=actual_mode_energy_nonneg G
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  simp only [mul_pow,sq_sqrt E,sq_sqrt T]
  nlinarith only [B]

#print axioms actual_closed_mode_uniform_height
#print axioms actual_closed_mode_rim_height
end AdS4CFT3.DiskQES.Angular
