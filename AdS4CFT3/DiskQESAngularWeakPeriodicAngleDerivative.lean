import AdS4CFT3.DiskQESAngularWeakLocalSobolev
import AdS4CFT3.DiskQESAngularCompactWeakTestAdmissibility
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightCorrection

/-!
# The true weak angular derivative across the full periodic seam

A local open-rectangle distribution derivative does not
alone identify the circle derivative. Genuine periodic
physical graph approximants give the actual angular
integration by parts for every periodic test on the whole
circle, because the two endpoint works coincide. Passing
actual L² height and weighted gradient convergence proves
the same full-circle weak derivative of the reconstructed
height. This is essential for genuine Fourier-mode
projection of the full periodic weak solution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def fullAngularWeightedTest (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=ψ x/sqrt (angularWeight x.1)

structure PeriodicAngularWeakTest (ψ v : ℝ×ℝ→ℝ) : Prop where
  seam : ∀t,ψ (t,2*π)=ψ (t,0)
  derivative : ∀t,∀φ∈Icc (0:ℝ) (2*π),HasDerivAt (fun θ=>ψ (t,θ)) (v (t,φ)) φ
  derivative_cont : ∀t,ContinuousOn (fun φ=>v (t,φ)) (Icc (0:ℝ) (2*π))
  height_test : MemLp v 2 diskMeasure
  gradient_test : MemLp (fullAngularWeightedTest ψ) 2 diskMeasure

theorem actual_periodic_angular_test_slice {ψ v : ℝ×ℝ→ℝ} (T : PeriodicAngularWeakTest ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {t : ℝ} (X : t∈Ioo (0:ℝ) 1):
    (∫φ in Ioc (0:ℝ) (2*π),h t φ*v (t,φ))+
      (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*fullAngularWeightedTest ψ (t,φ))=0 := by
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have E:(∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*fullAngularWeightedTest ψ (t,φ))=
      ∫φ in Ioc (0:ℝ) (2*π),graphAngular h t φ*ψ (t,φ):=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro φ Y
    unfold physicalWeightedA fullAngularWeightedTest measuredGraphA
    field_simp [(sqrt_pos.mpr W).ne']
  rw [E,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π),
    ←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have A0:ContinuousOn (h t) (Icc (0:ℝ) (2*π)):=fun φ _=>(H.jets.q0 t X φ).continuousAt.continuousWithinAt
  have R0:ContinuousOn (graphAngular h t) (Icc (0:ℝ) (2*π)):=fun φ _=>(H.jets.qφ t X φ).continuousAt.continuousWithinAt
  have Q0:ContinuousOn (fun φ=>ψ (t,φ)) (Icc (0:ℝ) (2*π)):=fun φ Y=>(T.derivative t φ Y).continuousAt.continuousWithinAt
  have A:IntervalIntegrable (fun φ=>h t φ*v (t,φ)) volume 0 (2*π):=
    (A0.mul (T.derivative_cont t)).intervalIntegrable_of_Icc (by positivity)
  have B:IntervalIntegrable (fun φ=>graphAngular h t φ*ψ (t,φ)) volume 0 (2*π):=
    (R0.mul Q0).intervalIntegrable_of_Icc (by positivity)
  rw [←intervalIntegral.integral_add A B]
  have D:∀φ∈uIcc (0:ℝ) (2*π),HasDerivAt (fun θ=>h t θ*ψ (t,θ))
      (h t φ*v (t,φ)+graphAngular h t φ*ψ (t,φ)) φ:=by
    intro φ Y;rw [uIcc_of_le (by positivity : (0:ℝ)≤2*π)] at Y
    apply ((H.jets.q0 t X φ).hasDerivAt.fun_mul (T.derivative t φ Y)).congr_deriv
    unfold graphAngular;ring
  have Z:=P t 0
  rw [zero_add] at Z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (A.add B),T.seam,Z,sub_self]

theorem actual_periodic_height_angular_full_test {ψ v : ℝ×ℝ→ℝ} (T : PeriodicAngularWeakTest ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    inner ℝ (diskPhysicalHeightL2 H) (T.height_test.toLp v)+
      inner ℝ ((diskEnergyVector H) 1) (T.gradient_test.toLp (fullAngularWeightedTest ψ))=0 := by
  change inner ℝ ((physical_graph_height_memLp H).toLp _) (T.height_test.toLp _)+
    inner ℝ ((physical_weighted_A_memLp H).toLp _) (T.gradient_test.toLp _)=0
  rw [actual_L2_inner_real,actual_L2_inner_real]
  have I:Integrable (fun x=>measuredGraphHeight h x*v x) diskMeasure:=
    (physical_graph_height_memLp H).integrable_mul T.height_test
  have J:Integrable (fun x=>physicalWeightedA h x*fullAngularWeightedTest ψ x) diskMeasure:=
    (physical_weighted_A_memLp H).integrable_mul T.gradient_test
  unfold diskMeasure at I J ⊢
  rw [integral_prod _ I,integral_prod _ J,←integral_add I.integral_prod_left J.integral_prod_left]
  have E:(fun t=>(∫φ in Ioc (0:ℝ) (2*π),h t φ*v (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*fullAngularWeightedTest ψ (t,φ)))=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _=>0:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t X
      exact actual_periodic_angular_test_slice T H P X
  change (∫t in Ioo (0:ℝ) 1,(∫φ in Ioc (0:ℝ) (2*π),h t φ*v (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*fullAngularWeightedTest ψ (t,φ)))=0
  rw [integral_congr_ae E];simp

theorem periodic_reconstructed_height_angular_full_weak_derivative {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    {ψ v : ℝ×ℝ→ℝ} (T : PeriodicAngularWeakTest ψ v):
    let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
    (∫x,z x*v x ∂diskMeasure)+(∫x,weakUnweightedA u x*ψ x ∂diskMeasure)=0 := by
  dsimp only
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  obtain ⟨g,L,A⟩:=periodic_closure_actual_height_approximants H P U
  have J:Tendsto (fun k=>(diskEnergyVector (g k).2.1) 1) atTop (𝓝 (u 1)):=
    (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  have B:Tendsto (fun _ : ℕ=>T.height_test.toLp v) atTop (𝓝 (T.height_test.toLp v)):=tendsto_const_nhds
  have C:Tendsto (fun _ : ℕ=>T.gradient_test.toLp (fullAngularWeightedTest ψ)) atTop
      (𝓝 (T.gradient_test.toLp (fullAngularWeightedTest ψ))):=tendsto_const_nhds
  have E:=(A.inner (𝕜:=ℝ) B).add (J.inner (𝕜:=ℝ) C)
  have F:Tendsto (fun k=>inner ℝ (diskPhysicalHeightL2 (g k).2.1) (T.height_test.toLp v)+
      inner ℝ ((diskEnergyVector (g k).2.1) 1) (T.gradient_test.toLp (fullAngularWeightedTest ψ))) atTop (𝓝 0):=
    tendsto_const_nhds.congr (fun k=>(actual_periodic_height_angular_full_test T (g k).2.1 (g k).2.2).symm)
  have W:=tendsto_nhds_unique E F
  have A0:=actual_L2_inner_real (Lp.memLp z) T.height_test
  have B0:=actual_L2_inner_real (Lp.memLp (u 1)) T.gradient_test
  rw [Lp.toLp_coeFn] at A0 B0
  rw [A0,B0] at W
  have X:(fun x=>u 1 x*fullAngularWeightedTest ψ x)=fun x=>weakUnweightedA u x*ψ x:=by
    funext x;unfold fullAngularWeightedTest weakUnweightedA;ring
  rw [X] at W;exact W

#print axioms periodic_reconstructed_height_angular_full_weak_derivative
end AdS4CFT3.DiskQES.Angular
