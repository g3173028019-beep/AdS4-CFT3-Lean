import AdS4CFT3.DiskQESAngularPrimalInverseAESubsequence

/-!
# True weighted Hilbert norm Fatou bound from actual a.e. component convergence
The squared physical energy norm is the integrated
actual two-component sum of squares. Genuine component
AE convergence and convergence of the scalar norm
sequence therefore imply the lower Fatou inequality
for the limiting actual weak gradient. This is a
physical L² measure statement, not a coercivity
assumption on the square-root area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualWeakEnergySquareDensity (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=(u 0 x)^2+(u 1 x)^2

theorem actual_weak_energy_square_density_integrable (u : DiskEnergyHilbert):
    Integrable (actualWeakEnergySquareDensity u) diskMeasure:=
  ((Lp.memLp (u 0)).integrable_sq).add ((Lp.memLp (u 1)).integrable_sq)

theorem actual_weak_energy_square_density_nonnegative (u : DiskEnergyHilbert):
    0≤ᵐ[diskMeasure] actualWeakEnergySquareDensity u:=ae_of_all _ fun _=>by unfold actualWeakEnergySquareDensity;positivity

theorem actual_weak_energy_square_density_integral (u : DiskEnergyHilbert):
    (∫x,actualWeakEnergySquareDensity u x ∂diskMeasure)=‖u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,actual_weak_energy_pair_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun _=>by unfold actualWeakEnergySquareDensity;ring

theorem actual_weak_energy_norm_fatou_of_ae_limit {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert} {c : ℝ}
    (A : ∀ᵐx ∂diskMeasure,
      Tendsto (fun n=>u n 0 x) atTop (𝓝 (v 0 x)) ∧ Tendsto (fun n=>u n 1 x) atTop (𝓝 (v 1 x)))
    (C : Tendsto (fun n=>‖u n‖^2) atTop (𝓝 c)):
    ‖v‖^2≤c := by
  have N:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (actualWeakEnergySquareDensity (u n) x)) atTop
      (𝓝 (ENNReal.ofReal (actualWeakEnergySquareDensity v x))) := by
    filter_upwards [A] with x X
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((X.1.pow 2).add (X.2.pow 2))
  have H:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure)
    (f:=fun n x=>ENNReal.ofReal (actualWeakEnergySquareDensity (u n) x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (actual_weak_energy_square_density_integrable (u n)).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (actualWeakEnergySquareDensity (u n) x)) atTop ∂diskMeasure)=
      ENNReal.ofReal (‖v‖^2):=by
    rw [←actual_weak_energy_square_density_integral v,ofReal_integral_eq_lintegral_ofReal
      (actual_weak_energy_square_density_integrable v) (actual_weak_energy_square_density_nonnegative v)]
    apply lintegral_congr_ae
    filter_upwards [N] with x X
    exact X.liminf_eq
  have E1:(fun n=>∫⁻x,ENNReal.ofReal (actualWeakEnergySquareDensity (u n) x) ∂diskMeasure)=
      fun n=>ENNReal.ofReal (‖u n‖^2):=by
    funext n
    rw [←actual_weak_energy_square_density_integral (u n)]
    exact (ofReal_integral_eq_lintegral_ofReal (actual_weak_energy_square_density_integrable (u n))
      (actual_weak_energy_square_density_nonnegative (u n))).symm
  have D:Tendsto (fun n=>ENNReal.ofReal (‖u n‖^2)) atTop (𝓝 (ENNReal.ofReal c)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp C
  rw [E0,E1,D.liminf_eq] at H
  have C0:0≤c:=ge_of_tendsto C (Eventually.of_forall fun n=>sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff C0).mp H

#print axioms actual_weak_energy_norm_fatou_of_ae_limit
end AdS4CFT3.DiskQES.Angular
