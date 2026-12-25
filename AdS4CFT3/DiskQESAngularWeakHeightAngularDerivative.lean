import AdS4CFT3.DiskQESAngularWeakHeightRadialDerivative

/-!
# True angular weak derivative of the reconstructed physical height

Like the radial identity, the angular derivative follows
from actual physical integration by parts and convergence
of the measured L² height and weighted gradient classes.
The cutoff test is inside the physical angular chart;
periodic chart gluing or pointwise boundary regularity is
not silently built into the conclusion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def angularCompactTest (a b : ℝ) (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=(Ioo a b).indicator (fun φ=>ψ (x.1,φ)) x.2

def angularWeightedCompactTest (a b : ℝ) (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=
  angularCompactTest a b (fun x=>ψ x/sqrt (angularWeight x.1)) x

structure PhysicalAngularWeakTest (a b : ℝ) (ψ v : ℝ×ℝ→ℝ) : Prop where
  positive : 0<a
  ordered : a<b
  interior : b<2*π
  left_zero : ∀t,ψ (t,a)=0
  right_zero : ∀t,ψ (t,b)=0
  derivative : ∀t,∀φ∈Icc a b,HasDerivAt (fun φ=>ψ (t,φ)) (v (t,φ)) φ
  derivative_cont : ∀t,ContinuousOn (fun φ=>v (t,φ)) (Icc a b)
  height_test : MemLp (angularCompactTest a b v) 2 diskMeasure
  gradient_test : MemLp (angularWeightedCompactTest a b ψ) 2 diskMeasure

theorem angular_cut_product_integral {a b : ℝ} (A : 0<a) (B : b<2*π) (f g : ℝ→ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),f φ*(Ioo a b).indicator g φ)=∫φ in Ioo a b,f φ*g φ := by
  have E:(fun φ=>f φ*(Ioo a b).indicator g φ)=(Ioo a b).indicator (fun φ=>f φ*g φ):=by
    funext φ;by_cases X:φ∈Ioo a b <;>simp [Set.indicator,X]
  rw [E,setIntegral_indicator measurableSet_Ioo,Set.inter_eq_right.mpr (show Ioo a b⊆Ioc (0:ℝ) (2*π) from
    fun φ T=>⟨A.trans T.1,T.2.le.trans B.le⟩)]

theorem physical_angular_test_slice_identity {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalAngularWeakTest a b ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {t : ℝ} (X : t∈Ioo (0:ℝ) 1):
    (∫φ in Ioc (0:ℝ) (2*π),h t φ*angularCompactTest a b v (t,φ))+
      (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*angularWeightedCompactTest a b ψ (t,φ))=0 := by
  change (∫φ in Ioc (0:ℝ) (2*π),h t φ*(Ioo a b).indicator (fun φ=>v (t,φ)) φ)+
    (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*(Ioo a b).indicator (fun φ=>ψ (t,φ)/sqrt (angularWeight t)) φ)=0
  rw [angular_cut_product_integral T.positive T.interior,angular_cut_product_integral T.positive T.interior]
  have E:(∫φ in Ioo a b,physicalWeightedA h (t,φ)*(ψ (t,φ)/sqrt (angularWeight t)))=
      ∫φ in Ioo a b,graphAngular h t φ*ψ (t,φ):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro φ Y
    have P:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
    change sqrt (angularWeight t)*graphAngular h t φ*(ψ (t,φ)/sqrt (angularWeight t))=_
    field_simp [(sqrt_pos.mpr P).ne']
  rw [E,←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le T.ordered.le,←intervalIntegral.integral_of_le T.ordered.le]
  have A0:ContinuousOn (fun x=>h t x) (Icc a b):=fun x _=>(H.jets.q0 t X x).continuousAt.continuousWithinAt
  have B0:ContinuousOn (fun x=>graphAngular h t x) (Icc a b):=fun x _=>(H.jets.qφ t X x).continuousAt.continuousWithinAt
  have C0:ContinuousOn (fun x=>ψ (t,x)) (Icc a b):=fun x Y=>(T.derivative t x Y).continuousAt.continuousWithinAt
  have A:ContinuousOn (fun φ=>h t φ*v (t,φ)) (Icc a b):=A0.mul (T.derivative_cont t)
  have B:ContinuousOn (fun φ=>graphAngular h t φ*ψ (t,φ)) (Icc a b):=B0.mul C0
  have I:IntervalIntegrable (fun φ=>h t φ*v (t,φ)) volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le T.ordered.le] using A
  have J:IntervalIntegrable (fun φ=>graphAngular h t φ*ψ (t,φ)) volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le T.ordered.le] using B
  rw [←intervalIntegral.integral_add I J]
  have D:∀φ∈uIcc a b,HasDerivAt (fun s=>h t s*ψ (t,s)) (h t φ*v (t,φ)+graphAngular h t φ*ψ (t,φ)) φ:=by
    intro φ Y;rw [uIcc_of_le T.ordered.le] at Y
    apply (((H.jets.q0 t X φ).hasDerivAt.fun_mul (T.derivative t φ Y))).congr_deriv
    unfold graphAngular;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (I.add J),T.left_zero t,T.right_zero t]
  ring

theorem actual_physical_height_angular_test {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalAngularWeakTest a b ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    inner ℝ (diskPhysicalHeightL2 H) (T.height_test.toLp (angularCompactTest a b v))+
      inner ℝ ((diskEnergyVector H) 1) (T.gradient_test.toLp (angularWeightedCompactTest a b ψ))=0 := by
  change inner ℝ ((physical_graph_height_memLp H).toLp _) (T.height_test.toLp _)+
    inner ℝ ((physical_weighted_A_memLp H).toLp _) (T.gradient_test.toLp _)=0
  rw [actual_L2_inner_real,actual_L2_inner_real]
  have I:Integrable (fun x=>measuredGraphHeight h x*angularCompactTest a b v x) diskMeasure:=
    (physical_graph_height_memLp H).integrable_mul T.height_test
  have J:Integrable (fun x=>physicalWeightedA h x*angularWeightedCompactTest a b ψ x) diskMeasure:=
    (physical_weighted_A_memLp H).integrable_mul T.gradient_test
  unfold diskMeasure at I J ⊢
  rw [integral_prod _ I,integral_prod _ J,←integral_add I.integral_prod_left J.integral_prod_left]
  have E:(fun t=>(∫φ in Ioc (0:ℝ) (2*π),h t φ*angularCompactTest a b v (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*angularWeightedCompactTest a b ψ (t,φ)))=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _=>0:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t X
      exact physical_angular_test_slice_identity T H X
  change (∫t in Ioo (0:ℝ) 1,(∫φ in Ioc (0:ℝ) (2*π),h t φ*angularCompactTest a b v (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),physicalWeightedA h (t,φ)*angularWeightedCompactTest a b ψ (t,φ)))=0
  rw [integral_congr_ae E];simp

theorem reconstructed_height_angular_weak_derivative {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalAngularWeakTest a b ψ v):
    inner ℝ (physicalClosureHeight H U) (T.height_test.toLp (angularCompactTest a b v))+
      inner ℝ (u 1) (T.gradient_test.toLp (angularWeightedCompactTest a b ψ))=0 := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  have A:=physical_closure_height_actual_limit H U g L
  have C:Continuous (fun p:DiskEnergyHilbert=>p 1):=(PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 2=>DiskGradientL2) 1)
  have B:=C.continuousAt.tendsto.comp L
  have E0:Tendsto (fun _ : ℕ=>T.height_test.toLp _) atTop (𝓝 (T.height_test.toLp _)):=tendsto_const_nhds
  have E1:Tendsto (fun _ : ℕ=>T.gradient_test.toLp _) atTop (𝓝 (T.gradient_test.toLp _)):=tendsto_const_nhds
  have E:=((A.inner (𝕜:=ℝ) E0).add (B.inner (𝕜:=ℝ) E1))
  have Z:Tendsto (fun n=>inner ℝ (diskPhysicalHeightL2 (g n).2) (T.height_test.toLp (angularCompactTest a b v))+
      inner ℝ ((diskEnergyVector (g n).2) 1) (T.gradient_test.toLp (angularWeightedCompactTest a b ψ))) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n;exact (actual_physical_height_angular_test T (g n).2).symm
  exact tendsto_nhds_unique E Z

#print axioms reconstructed_height_angular_weak_derivative
end AdS4CFT3.DiskQES.Angular
