import AdS4CFT3.DiskQESAngularPrimalAttainmentRegularizationNormBound

/-!
# Actual a.e. inverse-gradient convergence along a subsequence at an attained primal
If an exact physical affine QES exists, its true
normalized dual current is the unique optimizer
and regularized normalized currents converge
strongly L² to it. A common actual almost-everywhere
convergent subsequence of the two components follows.
The limiting current has positive gap AE (not
necessarily uniformly); the inverse formula is
continuous there and recovers both genuine primal
components. This proves pointwise inverse convergence
on a real physical-measure full subset.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_normalized_current_inverse_ae_subsequence {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert}
    (L : Tendsto (fun n=>exactWeakAreaForceVector (u n)) atTop (𝓝 (exactWeakAreaForceVector v))):
    ∃r:ℕ→ℕ,StrictMono r ∧
      ∀ᵐx ∂diskMeasure,
        Tendsto (fun n=>u (r n) 0 x) atTop (𝓝 (v 0 x)) ∧
        Tendsto (fun n=>u (r n) 1 x) atTop (𝓝 (v 1 x)) := by
  let j:=fun n=>exactWeakAreaForceVector (u n)
  let k:=exactWeakAreaForceVector v
  have A:Tendsto (fun n=>j n 0) atTop (𝓝 (k 0)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 0).continuousAt.tendsto.comp L
  have B:Tendsto (fun n=>j n 1) atTop (𝓝 (k 1)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  obtain ⟨s,S,S0⟩:=(tendstoInMeasure_of_tendsto_Lp A).exists_seq_tendsto_ae
  have B0:Tendsto (fun n=>j (s n) 1) atTop (𝓝 (k 1)):=B.comp S.tendsto_atTop
  obtain ⟨r,R,R0⟩:=(tendstoInMeasure_of_tendsto_Lp B0).exists_seq_tendsto_ae
  let p:=s ∘ r
  refine ⟨p,S.comp R,?_⟩
  have U0:∀ᵐx ∂diskMeasure,∀n,j n 0 x/sqrt (actualWeakDualGap (j n) x)=u n 0 x:=
    ae_all_iff.mpr fun n=>actual_weak_area_force_inverse_component_ae (u n) 0
  have U1:∀ᵐx ∂diskMeasure,∀n,j n 1 x/sqrt (actualWeakDualGap (j n) x)=u n 1 x:=
    ae_all_iff.mpr fun n=>actual_weak_area_force_inverse_component_ae (u n) 1
  filter_upwards [S0,R0,U0,U1,actual_weak_area_force_inverse_component_ae v 0,
    actual_weak_area_force_inverse_component_ae v 1,actual_weak_area_force_gap_positive_ae v] with x X Y F G V W D
  have X0:Tendsto (fun n=>j (p n) 0 x) atTop (𝓝 (k 0 x)):=X.comp R.tendsto_atTop
  have Y0:Tendsto (fun n=>j (p n) 1 x) atTop (𝓝 (k 1 x)):=Y
  have Q:Tendsto (fun n=>actualWeakDualGap (j (p n)) x) atTop (𝓝 (actualWeakDualGap k x)):=
    tendsto_const_nhds.sub (((X0.pow 2).add (Y0.pow 2)).const_mul _)
  have T:Tendsto (fun n=>sqrt (actualWeakDualGap (j (p n)) x)) atTop (𝓝 (sqrt (actualWeakDualGap k x))):=
    continuous_sqrt.continuousAt.tendsto.comp Q
  have T0:0<sqrt (actualWeakDualGap k x):=sqrt_pos.mpr D
  have H0:=X0.div T T0.ne'
  have H1:=Y0.div T T0.ne'
  rw [show k 0 x/sqrt (actualWeakDualGap k x)=v 0 x from V] at H0
  rw [show k 1 x/sqrt (actualWeakDualGap k x)=v 1 x from W] at H1
  exact ⟨H0.congr (fun n=>F (p n)),H1.congr (fun n=>G (p n))⟩

theorem actual_regularized_primal_inverse_ae_subsequence {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    ∃r:ℕ→ℕ,StrictMono r ∧
      ∀ᵐx ∂diskMeasure,
        Tendsto (fun n=>(actualRegularizedPrimalSequence H P F eps (r n)).1 0 x) atTop (𝓝 (u.1 0 x)) ∧
        Tendsto (fun n=>(actualRegularizedPrimalSequence H P F eps (r n)).1 1 x) atTop (𝓝 (u.1 1 x)) := by
  obtain ⟨J,_,M⟩:=actual_exact_affine_qes_dual_attainment H P F E u Q
  exact actual_normalized_current_inverse_ae_subsequence
    (actual_penalized_dual_currents_converge_optimal H P F eps _ J M).1

#print axioms actual_regularized_primal_inverse_ae_subsequence
end AdS4CFT3.DiskQES.Angular
