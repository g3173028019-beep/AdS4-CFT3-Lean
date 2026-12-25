import AdS4CFT3.DiskQESAngularGalerkinStrongLimit

/-!
# Conditional full physical QES from a dense nested Galerkin limit
For nested actual physical periodic trial spaces with dense
union, true Galerkin stationary solutions of supplied
continuous convex state entropy, and a uniform actual
finite scaled-slope bound, the previously established
strong limit minimizes the true generalized entropy on the
entire complete periodic physical gradient space.
Continuity of the true area/state functional transfers
global trial-space minima to the dense union, then to
every complete physical direction. Exact first variation
therefore gives the full projected weak QES residual zero.
Density and the uniform scaled-slope bound remain explicit
a priori assumptions; no unrestricted nonradial existence
is inferred from the finite-dimensional theorem alone.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_nested_galerkin_dense_full_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P)) (M : Monotone W)
    (W0 : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    (u : ℕ→periodicPhysicalClosure H P) (U : ∀n,u n∈W n)
    (B : ∀n,∀ᵐx ∂diskMeasure,x.1^2*((u n).1 0 x^2+(u n).1 1 x^2)≤1)
    (S : ∀n,∀v∈W n,inner ℝ (exactPeriodicQESResidual H P (u n) (Ψ (periodicHeightOperator H P (u n))) eps) v=0):
    ∃v:periodicPhysicalClosure H P,Tendsto u atTop (𝓝 v) ∧
      exactPeriodicQESResidual H P v (Ψ (periodicHeightOperator H P v)) eps=0 ∧
      ∀w:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P Q v eps≤actualExactWeakGeneralizedEntropy H P Q w eps := by
  obtain ⟨v,V⟩:=actual_nested_galerkin_strong_convergence H P Q C Ψ D E W M u U B S
  let f:=fun w:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P Q w eps
  have F:Continuous f:=
    ((weak_physical_area_continuity.comp continuous_subtype_val).div_const eps).add
      (QC.comp (periodicHeightOperator H P).continuous)
  have L:Tendsto (fun n=>f (u n)) atTop (𝓝 (f v)):=F.continuousAt.tendsto.comp V
  have A:∀w∈⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P)),f v≤f w:=by
    intro w X
    obtain ⟨n,N⟩:=mem_iUnion.mp X
    have K:∀ᶠm in atTop,f (u m)≤f w:=by
      filter_upwards [eventually_ge_atTop n] with m J
      let a:W m:=⟨u m,U m⟩
      let b:W m:=⟨w,M J N⟩
      exact actual_exact_galerkin_global_minimum H P (W m) Q C Ψ D E a
        (fun z=>S m z.1 z.2) b
    exact le_of_tendsto_of_tendsto L tendsto_const_nhds K
  have Z:IsClosed {w:periodicPhysicalClosure H P | f v≤f w}:=isClosed_le continuous_const F
  have Z0:(⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P)))⊆{w | f v≤f w}:=A
  have G:∀w:periodicPhysicalClosure H P,f v≤f w:=by
    have K:=closure_minimal Z0 Z
    rw [W0.closure_eq] at K
    exact fun w=>K (mem_univ w)
  refine ⟨v,V,?_,G⟩
  apply actual_exact_qes_line_minimum_necessary H P Q v _ (D _) eps
  intro w
  have J:∀s:ℝ,f v≤f (v+s • w):=fun s=>G _
  change IsLocalMin (fun s:ℝ=>f (v+s • w)) 0
  exact Filter.Eventually.of_forall fun s=>by simpa only [zero_smul,add_zero] using J s

#print axioms actual_nested_galerkin_dense_full_qes
end AdS4CFT3.DiskQES.Angular
