import AdS4CFT3.DiskQESAngularPhysicalHeightReconstruction

/-!
# True weak radial derivative of the reconstructed energy-space height

For compact interior C¹ radial test functions (with an
arbitrary angular profile), actual graph gradients satisfy
the ordinary integration-by-parts identity, with the exact
physical radial weight absorbed into the test. Passing to
the complete weighted-gradient limit and the canonically
reconstructed L² height proves the same weak derivative
identity for the complete correction. The test's two
square-integrability conditions are explicit standard
analytic conditions, not assumptions of the variational
identity. No pointwise regularity is inferred from L².
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialCompactTest (a b : ℝ) (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=(Ioo a b).indicator (fun t=>ψ (t,x.2)) x.1

def radialWeightedCompactTest (a b : ℝ) (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=
  radialCompactTest a b (fun x=>ψ x/sqrt (radialWeight x.1)) x

structure PhysicalRadialWeakTest (a b : ℝ) (ψ v : ℝ×ℝ→ℝ) : Prop where
  positive : 0<a
  ordered : a<b
  interior : b<1
  left_zero : ∀φ,ψ (a,φ)=0
  right_zero : ∀φ,ψ (b,φ)=0
  derivative : ∀φ,∀t∈Icc a b,HasDerivAt (fun t=>ψ (t,φ)) (v (t,φ)) t
  derivative_cont : ∀φ,ContinuousOn (fun t=>v (t,φ)) (Icc a b)
  height_test : MemLp (radialCompactTest a b v) 2 diskMeasure
  gradient_test : MemLp (radialWeightedCompactTest a b ψ) 2 diskMeasure

theorem radial_cut_product_integral {a b : ℝ} (A : 0<a) (B : b<1) (f g : ℝ→ℝ):
    (∫t in Ioo (0:ℝ) 1,f t*(Ioo a b).indicator g t)=∫t in Ioo a b,f t*g t := by
  have E:(fun t=>f t*(Ioo a b).indicator g t)=(Ioo a b).indicator (fun t=>f t*g t):=by
    funext t;by_cases X:t∈Ioo a b <;>simp [Set.indicator,X]
  rw [E,setIntegral_indicator measurableSet_Ioo,Set.inter_eq_right.mpr (show Ioo a b⊆Ioo (0:ℝ) 1 from
    fun t T=>⟨A.trans T.1,T.2.trans B⟩)]

theorem physical_radial_test_slice_identity {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalRadialWeakTest a b ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (φ : ℝ):
    (∫t in Ioo (0:ℝ) 1,h t φ*radialCompactTest a b v (t,φ))+
      (∫t in Ioo (0:ℝ) 1,physicalWeightedR h (t,φ)*radialWeightedCompactTest a b ψ (t,φ))=0 := by
  have Z:Icc a b⊆Ioo (0:ℝ) 1:=fun t X=>⟨T.positive.trans_le X.1,X.2.trans_lt T.interior⟩
  change (∫t in Ioo (0:ℝ) 1,h t φ*(Ioo a b).indicator (fun t=>v (t,φ)) t)+
    (∫t in Ioo (0:ℝ) 1,physicalWeightedR h (t,φ)*(Ioo a b).indicator (fun t=>ψ (t,φ)/sqrt (radialWeight t)) t)=0
  rw [radial_cut_product_integral T.positive T.interior,radial_cut_product_integral T.positive T.interior]
  have E:(∫t in Ioo a b,physicalWeightedR h (t,φ)*(ψ (t,φ)/sqrt (radialWeight t)))=
      ∫t in Ioo a b,graphRadial h t φ*ψ (t,φ):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t X
    have P:0<radialWeight t:=div_pos (ang_pos (Z (Ioo_subset_Icc_self X))) (sq_pos_of_pos (T.positive.trans X.1))
    change sqrt (radialWeight t)*graphRadial h t φ*(ψ (t,φ)/sqrt (radialWeight t))=_
    field_simp [(sqrt_pos.mpr P).ne']
  rw [E,←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le T.ordered.le,←intervalIntegral.integral_of_le T.ordered.le]
  have A0:ContinuousOn (fun x=>h x φ) (Icc a b):=fun x X=>(H.jets.p0 x (Z X) φ).continuousAt.continuousWithinAt
  have B0:ContinuousOn (fun x=>graphRadial h x φ) (Icc a b):=fun x X=>(H.jets.pt x (Z X) φ).continuousAt.continuousWithinAt
  have C0:ContinuousOn (fun x=>ψ (x,φ)) (Icc a b):=fun x X=>(T.derivative φ x X).continuousAt.continuousWithinAt
  have A:ContinuousOn (fun t=>h t φ*v (t,φ)) (Icc a b):=A0.mul (T.derivative_cont φ)
  have B:ContinuousOn (fun t=>graphRadial h t φ*ψ (t,φ)) (Icc a b):=B0.mul C0
  have I:IntervalIntegrable (fun t=>h t φ*v (t,φ)) volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le T.ordered.le] using A
  have J:IntervalIntegrable (fun t=>graphRadial h t φ*ψ (t,φ)) volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le T.ordered.le] using B
  rw [←intervalIntegral.integral_add I J]
  have D:∀t∈uIcc a b,HasDerivAt (fun s=>h s φ*ψ (s,φ)) (h t φ*v (t,φ)+graphRadial h t φ*ψ (t,φ)) t:=by
    intro t X;rw [uIcc_of_le T.ordered.le] at X
    apply (((H.jets.p0 t (Z X) φ).hasDerivAt.fun_mul (T.derivative φ t X))).congr_deriv
    unfold graphRadial;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (I.add J),T.left_zero φ,T.right_zero φ]
  ring

theorem actual_physical_height_radial_test {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalRadialWeakTest a b ψ v)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    inner ℝ (diskPhysicalHeightL2 H) (T.height_test.toLp (radialCompactTest a b v))+
      inner ℝ ((diskEnergyVector H) 0) (T.gradient_test.toLp (radialWeightedCompactTest a b ψ))=0 := by
  change inner ℝ ((physical_graph_height_memLp H).toLp _) (T.height_test.toLp _)+
    inner ℝ ((physical_weighted_R_memLp H).toLp _) (T.gradient_test.toLp _)=0
  rw [actual_L2_inner_real,actual_L2_inner_real]
  have I:Integrable (fun x=>measuredGraphHeight h x*radialCompactTest a b v x) diskMeasure:=
    (physical_graph_height_memLp H).integrable_mul T.height_test
  have J:Integrable (fun x=>physicalWeightedR h x*radialWeightedCompactTest a b ψ x) diskMeasure:=
    (physical_weighted_R_memLp H).integrable_mul T.gradient_test
  unfold diskMeasure at I J ⊢
  rw [integral_prod_symm _ I,integral_prod_symm _ J,←integral_add I.integral_prod_right J.integral_prod_right]
  have E:(fun φ=>(∫t in Ioo (0:ℝ) 1,h t φ*radialCompactTest a b v (t,φ))+
    (∫t in Ioo (0:ℝ) 1,physicalWeightedR h (t,φ)*radialWeightedCompactTest a b ψ (t,φ)))=fun _=>0:=
      funext (physical_radial_test_slice_identity T H)
  change (∫φ in Ioc (0:ℝ) (2*π),(∫t in Ioo (0:ℝ) 1,h t φ*radialCompactTest a b v (t,φ))+
    (∫t in Ioo (0:ℝ) 1,physicalWeightedR h (t,φ)*radialWeightedCompactTest a b ψ (t,φ)))=0
  rw [E];simp

theorem reconstructed_height_radial_weak_derivative {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalRadialWeakTest a b ψ v):
    inner ℝ (physicalClosureHeight H U) (T.height_test.toLp (radialCompactTest a b v))+
      inner ℝ (u 0) (T.gradient_test.toLp (radialWeightedCompactTest a b ψ))=0 := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  have A:=physical_closure_height_actual_limit H U g L
  have C:Continuous (fun p:DiskEnergyHilbert=>p 0):=(PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 2=>DiskGradientL2) 0)
  have B:=C.continuousAt.tendsto.comp L
  have E0:Tendsto (fun _ : ℕ=>T.height_test.toLp _) atTop (𝓝 (T.height_test.toLp _)):=tendsto_const_nhds
  have E1:Tendsto (fun _ : ℕ=>T.gradient_test.toLp _) atTop (𝓝 (T.gradient_test.toLp _)):=tendsto_const_nhds
  have E:=((A.inner (𝕜:=ℝ) E0).add (B.inner (𝕜:=ℝ) E1))
  have Z:Tendsto (fun n=>inner ℝ (diskPhysicalHeightL2 (g n).2) (T.height_test.toLp (radialCompactTest a b v))+
      inner ℝ ((diskEnergyVector (g n).2) 0) (T.gradient_test.toLp (radialWeightedCompactTest a b ψ))) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n;exact (actual_physical_height_radial_test T (g n).2).symm
  exact tendsto_nhds_unique E Z

#print axioms reconstructed_height_radial_weak_derivative
end AdS4CFT3.DiskQES.Angular
