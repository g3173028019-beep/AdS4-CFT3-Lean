import AdS4CFT3.DiskQESAngularGalerkinDensePhysicalLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniform actual scaled-slope bound survives the strong physical gradient limit
The strong L² convergence of each genuine weighted
gradient component yields a common almost-everywhere
convergent subsequence. The actual pointwise closed
inequality t²(|u₀|²+|u₁|²)≤1 thus survives in the
physical-measure AE sense. This transfers the genuine
finite-slope local Hessian bound to the full Galerkin
limit, when the uniform bound on the approximate
solutions has actually been established.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_scaled_slope_bound_strong_limit {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert}
    (L : Tendsto u atTop (𝓝 v))
    (B : ∀n,∀ᵐx ∂diskMeasure,x.1^2*((u n 0 x)^2+(u n 1 x)^2)≤1):
    ∀ᵐx ∂diskMeasure,x.1^2*((v 0 x)^2+(v 1 x)^2)≤1 := by
  have A:Tendsto (fun n=>u n 0) atTop (𝓝 (v 0)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 0).continuousAt.tendsto.comp L
  have C:Tendsto (fun n=>u n 1) atTop (𝓝 (v 1)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  obtain ⟨s,S,S0⟩:=(tendstoInMeasure_of_tendsto_Lp A).exists_seq_tendsto_ae
  have C0:Tendsto (fun n=>u (s n) 1) atTop (𝓝 (v 1)):=C.comp S.tendsto_atTop
  obtain ⟨r,R,R0⟩:=(tendstoInMeasure_of_tendsto_Lp C0).exists_seq_tendsto_ae
  have B0:∀ᵐx ∂diskMeasure,∀n,x.1^2*((u n 0 x)^2+(u n 1 x)^2)≤1:=ae_all_iff.mpr B
  filter_upwards [S0,R0,B0] with x X Y Z
  have X0:Tendsto (fun n=>(u (s (r n)) 0 x)) atTop (𝓝 (v 0 x)):=X.comp R.tendsto_atTop
  have Y0:Tendsto (fun n=>(u (s (r n)) 1 x)) atTop (𝓝 (v 1 x)):=Y
  have K:=((X0.pow 2).add (Y0.pow 2)).const_mul (x.1^2)
  exact le_of_tendsto K (Eventually.of_forall fun n=>Z (s (r n)))

#print axioms actual_scaled_slope_bound_strong_limit
end AdS4CFT3.DiskQES.Angular
