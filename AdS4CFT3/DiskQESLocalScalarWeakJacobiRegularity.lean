import AdS4CFT3.DiskQESLocalScalarFirstOrder
import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent

/-!
# Classical local regularity of the physical scalar weak Jacobi system

On a compact interior radial interval, a weak height
moment with integrable derivative and the corresponding
weak shifted Jacobi current satisfy a true first-order
system in distribution form. The actual scalar weak
primitive theorem gives locally absolutely continuous
representatives of both. Their derivative right-hand
sides then become continuous, giving actual differentiable
representatives by the ordinary fundamental theorem. With
a differentiable radial cubic source-current moment this
yields the genuine classical second-order radial Jacobi
equation, not merely an assumed elliptic regularity
interface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT

theorem actual_local_scalar_weak_jacobi_regular {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (q : ℕ) (f g A B AD : ℝ→ℝ)
    (AC : ContinuousOn A (Icc r s)) (BC : ContinuousOn B (Icc r s))
    (DA : ∀t∈Ioo r s,HasDerivAt A (AD t) t)
    (W0 : ScalarWeakDerivativeOn r s f g)
    (W1 : ScalarWeakDerivativeOn r s (fun t=>radialWeight t*g t-A t)
      (fun t=>(q:ℝ)^2*angularWeight t*f t+(q:ℝ)*B t)):
    ∃u:ℝ→ℝ, ContinuousOn u (Icc r s) ∧
      (∀ᵐt ∂volume.restrict (Ioo r s),u t=f t) ∧
      (∀ᵐt ∂volume.restrict (Ioo r s),deriv u t=g t) ∧
      (∀t∈Ioo r s,DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
        HasDerivAt (fun x=>radialWeight x*deriv u x)
          ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t+AD t) t) := by
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have PC:ContinuousOn radialWeight (Icc r s):=fun t T=>(jacobi_radial_weight_d (Z t T)).continuousAt.continuousWithinAt
  have WC:ContinuousOn angularWeight (Icc r s):=fun t T=>(jacobi_angular_weight_d (Z t T)).continuousAt.continuousWithinAt
  have PN:∀t∈Icc r s,radialWeight t≠0:=fun t T=>(div_pos (ang_pos (Z t T)) (sq_pos_of_pos (Z t T).1)).ne'
  obtain ⟨u,v,H⟩:=actual_local_scalar_first_order RS q radialWeight angularWeight f g A B PC WC PN AC BC W0 W1
  refine ⟨u,H.heightContinuous,H.heightMeasured,H.slopeMeasured,?_⟩
  intro t T
  have N:=PN t (Ioo_subset_Icc_self T)
  have Dp:HasDerivAt radialWeight (-2/t^3) t:=jacobi_radial_weight_d (Z t (Ioo_subset_Icc_self T))
  refine ⟨(H.heightDerivative t T).differentiableAt,?_,?_⟩
  · apply (((H.fluxDerivative t T).fun_add (DA t T)).fun_div Dp N).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (H.heightDerivative x X).deriv
  · apply ((H.fluxDerivative t T).fun_add (DA t T)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [(H.heightDerivative x X).deriv]
    field_simp [PN x (Ioo_subset_Icc_self X)]

#print axioms actual_local_scalar_weak_jacobi_regular
end AdS4CFT3.DiskQES.Angular
