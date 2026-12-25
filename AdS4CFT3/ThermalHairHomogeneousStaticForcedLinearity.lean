import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedCompleteness

/-!
# Exact linearity of the actual two-independent-static-source solution family

The underlying forced scalar master is linear in both the
scalar field and the independent conserved thermal charge.
For regular solutions at (a,J) and (b,K), any actual
linear combination solves the original equation at
(ca+db,cJ+dK), and remains in the complete regular
Volterra class. Hence the entire genuine static
solution space is two-dimensional in its physical tip
data, not a formal linearization of a one-parameter
dynamic retarded family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def staticScalarCombine (c d:ℂ) (v w:ℝ→ℂ) (r:ℝ):ℂ:=c*v r+d*w r

theorem staticScalarCombine_derivative {R:ℝ} {v w:ℝ→ℂ} (c d:ℂ)
    (V:∀r>R,DifferentiableAt ℝ v r) (W:∀r>R,DifferentiableAt ℝ w r)
    {r:ℝ} (hr:R<r):
    HasDerivAt (staticScalarCombine c d v w) (c*deriv v r+d*deriv w r) r:=
  (((V r hr).hasDerivAt.const_mul c).fun_add ((W r hr).hasDerivAt.const_mul d))

theorem forcedStaticDifferential_linear {R:ℝ} {U Q S:ℝ→ℂ} {p:ℝ→ℝ}
    {v w:ℝ→ℂ} (V:ForcedStaticDifferential R U Q p v) (W:ForcedStaticDifferential R U S p w)
    (c d:ℂ):
    ForcedStaticDifferential R U (staticScalarCombine c d Q S) p (staticScalarCombine c d v w):=by
  let f:=staticScalarCombine c d v w
  have F(r:ℝ)(hr:R<r):HasDerivAt f (c*deriv v r+d*deriv w r) r:=
    staticScalarCombine_derivative c d V.field W.field hr
  refine ⟨fun r hr=>(F r hr).differentiableAt,?_⟩
  intro r hr
  have E:Jost.momentum p f=ᶠ[𝓝 r] (fun x=>c*Jost.momentum p v x+d*Jost.momentum p w x):=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    unfold Jost.momentum
    rw [(F x hx).deriv]
    ring
  apply (((V.momentum r hr).const_mul c).fun_add ((W.momentum r hr).const_mul d)
    |>.congr_of_eventuallyEq E).congr_deriv
  unfold staticScalarCombine
  ring

theorem actual_static_thermal_source_linear (P:PhysicalWeylProblem) (c d J K:ℂ):
    staticScalarCombine c d (actualStaticThermalLoad P J) (actualStaticThermalLoad P K)=
      actualStaticThermalLoad P (c*J+d*K):=by
  funext r
  unfold staticScalarCombine actualStaticThermalLoad
  ring

theorem ActualHomogeneousJostData.actual_static_forced_solution_linear
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a b J K:ℂ} {v w:ℝ→ℂ}
    (V:ActualStaticForcedSolution P a J v) (W:ActualStaticForcedSolution P b K w) (c d:ℂ):
    ActualStaticForcedSolution P (c*a+d*b) (c*J+d*K) (staticScalarCombine c d v w):=by
  have F:=forcedStaticDifferential_linear
    (actual_static_forced_differential_readout B V.field V.master)
    (actual_static_forced_differential_readout B W.field W.master) c d
  rw [actual_static_thermal_source_linear] at F
  have C:Continuous (staticScalarCombine c d v w):=
    (V.volterra.continuous.const_mul c).add (W.volterra.continuous.const_mul d)
  have h0:staticScalarCombine c d v w P.R=c*a+d*b:=by
    unfold staticScalarCombine
    rw [V.volterra.horizon,W.volterra.horizon]
  have Vtip:=A.actual_static_forced_regular_derivative_trace T V
  have Wtip:=A.actual_static_forced_regular_derivative_trace T W
  have t:=(Vtip.const_mul c).add (Wtip.const_mul d)
  have tip:Tendsto (deriv (staticScalarCombine c d v w)) (𝓝[>]P.R) (𝓝
      (c*(((A.u0:ℂ)*a+2*J*((p₀+P.R*p₁:ℝ):ℂ))/((P.R^2*A.k:ℝ):ℂ))+
       d*(((A.u0:ℂ)*b+2*K*((p₀+P.R*p₁:ℝ):ℂ))/((P.R^2*A.k:ℝ):ℂ)))):=by
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (staticScalarCombine_derivative c d V.field W.field hr).deriv.symm
  exact A.actual_static_regular_forced_field_complete B T C h0 F.field
    (actual_static_forced_master_readout B (c*J+d*K) F) tip

theorem ActualHomogeneousJostData.actual_static_forced_two_basis
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v h q:ℝ→ℂ}
    (V:ActualStaticForcedSolution P a J v)
    (H:ActualStaticForcedSolution P 1 0 h)
    (Q:ActualStaticForcedSolution P 0 1 q):
    EqOn v (staticScalarCombine a J h q) (Ici P.R):=by
  have E:=A.actual_static_forced_solution_linear B T H Q a J
  simp only [mul_one,mul_zero,add_zero,zero_add] at E
  exact A.actual_static_forced_global_unique T V E

#print axioms ActualHomogeneousJostData.actual_static_forced_solution_linear
#print axioms ActualHomogeneousJostData.actual_static_forced_two_basis
end AdS4CFT3.Scalar.Thermal.Homogeneous
